import PowerMajorization.ClosureMain
import PowerMajorization.MixConvex
import PowerMajorization.OrderAtoms

noncomputable section
namespace PowerMajorization
open Real Filter Topology Module
variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ} [NeZero d]

def Balanced.transpose (D : Balanced ι) : Balanced ι where
  entry i j := D.entry j i
  nonneg i j := D.nonneg j i
  rows := D.cols
  cols := D.rows

def Balanced.matrix (D : Balanced ι) : Matrix ι ι ℝ := Matrix.of D.entry

open scoped Matrix in
theorem matrix_majorization (x y : Law ι) :
    Majorizes x y ↔ ∃ D : Balanced ι, D.matrix *ᵥ y.val = x.val := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨D.transpose,funext fun j => ?_⟩
    change (∑ i, D.entry i j * y i) = x j
    simpa only [mul_comm] using h j
  rintro ⟨D,h⟩
  refine ⟨D.transpose,fun j => ?_⟩
  have e : (∑ i, D.entry j i * y i) = x j := congrFun h j
  change (∑ i, y i * D.entry j i) = x j
  simpa only [mul_comm] using e

omit [NeZero d] in
open scoped Matrix in
theorem matrix_partial_sums (x y : ProbVec d) :
    (∃ D : DoublyStochastic d, D.matrix *ᵥ y.val = x.val) ↔ DescendingSums x y := by
  rw [← majorizes_iff_descending,matrix_majorization]

theorem binary_equivalences (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ) :
    ((∃ n : ℕ, 1 ≤ n ∧ Converts (copies Y n) (copies X n)) ↔
      ∀ᶠ n : ℕ in atTop, Converts (copies Y n) (copies X n)) ∧
    ((∀ᶠ n : ℕ in atTop, Converts (copies Y n) (copies X n)) ↔ Criterion Y X) :=
  ⟨(binary_order Y X).1.trans (binary_order Y X).2.symm,(binary_order Y X).2⟩

theorem convolution_difference {μ ν : Atoms} {m : ℝ}
    (bμ : Bottom μ m) (bν : Bottom ν m) (n : ℕ) (z : ℝ) :
    put (μ^n) (n*m+z) - put (ν^n) (n*m+z) =
      exp (n*m-m) * ∑ j ∈ Finset.range n,
        ((edgeStep μ m ^ j * edgeStep ν m ^ (n-1-j)) (put μ - put ν)) (m+z) := by
  have h : Commute (edgeStep μ m) (edgeStep ν m) := by
    unfold edgeStep
    exact ((off_commute μ ν m).add_right ((Commute.one_right _).smul_right _)).add_left
      ((Commute.one_left _).smul_left _)
  have sub : (edgeStep μ m - edgeStep ν m) (edgeSeed m) = put μ - put ν := by
    rw [LinearMap.sub_apply,edge_put bμ,edge_put bν]
  rw [← edge_put_pow bμ,← edge_put_pow bν,← mul_sub,← Pi.sub_apply,← LinearMap.sub_apply,
    ← h.geom_sum₂_mul n,mul_apply_eq_comp,sub]
  simp only [LinearMap.sum_apply,Finset.sum_apply,Nat.sub_sub,add_comm]

theorem convolution_grouped {μ ν : Atoms} {m : ℝ}
    (bμ : Bottom μ m) (bν : Bottom ν m) (eq : μ.coeff m = ν.coeff m) (n : ℕ) (z : ℝ) :
    put (μ^n) (n*m+z) - put (ν^n) (n*m+z) =
      exp (n*m-m) * ∑ k ∈ Finset.range n, ((n.choose (k+1):ℝ) * μ.coeff m ^ (n-(k+1))) *
        ∑ i ∈ Finset.range (k+1),
          ((off μ m ^ i * off ν m ^ (k-i)) (put μ - put ν)) (m+z) := by
  rw [edge_difference bμ bν eq,edgeSum_apply]
  simp only [edgeWeight,edgeSlice,LinearMap.sum_apply,Finset.sum_apply]

def Coincident (μ ν : Atoms) : Prop :=
  moment μ 0 = moment ν 0 ∧
    ∃ m, Bottom μ m ∧ Bottom ν m ∧ μ.coeff m = ν.coeff m

theorem lower_trigger (x y : ProbVec d) :
    Coincident (law (encode y)) (law (encode x)) ↔ supportCount y = supportCount x ∧
    ∃ a, LeastPositive y a ∧ LeastPositive x a ∧ countAt y a = countAt x a := by
  rw [Coincident,encode_coincident,encode_zero,encode_zero,mul_right_inj'
    (inv_ne_zero (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0)),Nat.cast_inj]

theorem upper_trigger (x y : ProbVec d) :
    Coincident (law (flip (encode y))) (law (flip (encode x))) ↔
    ∃ a, GreatestValue y a ∧ GreatestValue x a ∧ countAt y a = countAt x a := by
  rw [Coincident,flip_encode_coincident,moment_flip,moment_flip,sub_zero,
    encode_one,encode_one,eq_self,true_and]

theorem inactive_test {μ ν : Atoms} (h : ¬ Coincident μ ν) : LeftTest μ ν :=
  fun he m bμ bν eq => (h ⟨he,m,bμ,bν,eq⟩).elim

omit [NeZero d] in
theorem logSum_positive_part (x : ProbVec d) :
    logSum x = ∑ i, if 0 < x i then log (x i) else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (x.nonneg i).eq_or_lt with e|e
  · simp [← e]
  simp [e]

omit [NeZero d] in
theorem weak_support {x y : ProbVec d} (h : ∀ s : ℝ, 0 < s → s < 1 →
    powerSum y s ≤ powerSum x s) : supportCount y ≤ supportCount x := by
  have he : powerSum y 0 ≤ powerSum x 0 :=
    le_of_tendsto_of_tendsto
      ((powerSum_deriv_zero y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((powerSum_deriv_zero x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show ∀ᶠ s : ℝ in 𝓝[>] 0, powerSum y s ≤ powerSum x s from by
        filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds zero_lt_one).filter_mono
          nhdsWithin_le_nhds] with s hs ht
        exact h s hs ht)
  simpa only [powerSum_at_zero,Nat.cast_le] using he

theorem closure_positive_powers (x y : ProbVec d) (hy : ∀ i, 0 < y i) :
    x.val ∈ closure (PowerMajorizationSet d y) ↔
      (∀ s : ℝ, 0 < s → s < 1 → powerSum y s ≤ powerSum x s) ∧
      (∀ s : ℝ, 1 < s → powerSum x s ≤ powerSum y s) ∧
      (∀ s : ℝ, s < 0 → powerSum x s ≤ powerSum y s) := by
  rw [closure_positive x y hy]
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2.1,?_,h.2.2⟩⟩
  apply supportCount_full_iff.mp
  exact le_antisymm (supportCount_bound _) ((supportCount_full_iff.mpr hy).symm.trans_le
    (weak_support h.1))

/-- The order set is the union over admissible powers for fixed target y.
No individual tensor length or closure is used in this convexity conclusion. -/
theorem convex_power_set (y : ProbVec d) : Convex ℝ (PowerMajorizationSet d y) := power_convex y

theorem exact_power_set (x y : ProbVec d) :
    (x.val ∈ PowerMajorizationSet d y ↔ VectorTest x y) ∧
    ((∃ n : ℕ, 1 ≤ n ∧ Majorizes (tensorPow x n) (tensorPow y n)) ↔
      ∀ᶠ n : ℕ in atTop, Majorizes (tensorPow x n) (tensorPow y n)) ∧
    Convex ℝ (PowerMajorizationSet d y) ∧
    (x.val ∈ closure (PowerMajorizationSet d y) ↔ WeakTest x y) :=
  ⟨(power_membership x y).1,power_eventual x y,power_convex y,power_closure x y⟩

end PowerMajorization