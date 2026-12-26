import PowerMajorization.Core

noncomputable section
namespace PowerMajorization
open Module Finset Real

abbrev EdgeOperator := End ℝ (ℝ → ℝ)

def off (μ : Atoms) (m : ℝ) : EdgeOperator where
  toFun f t := ∑ u ∈ μ.coeff.support.erase m, (μ.coeff u * exp (u-m)) * f (t-(u-m))
  map_add' f g := by
    ext t
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r f := by
    ext t
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun u _ => mul_left_comm _ _ _)

def edgeStep (μ : Atoms) (m : ℝ) : EdgeOperator :=
  off μ m + μ.coeff m • (1 : EdgeOperator)

theorem off_apply (μ : Atoms) (m : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    off μ m f t = ∑ u ∈ μ.coeff.support.erase m, (μ.coeff u * exp (u-m)) * f (t-(u-m)) := rfl

theorem off_commute (μ ν : Atoms) (m : ℝ) : Commute (off μ m) (off ν m) := by
  change _ * _ = _ * _
  ext f t
  simp only [mul_apply_eq_comp,off_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [sub_right_comm t,mul_left_comm]

theorem edgeStep_apply {μ : Atoms} {m : ℝ} (b : Bottom μ m) (f : ℝ → ℝ) (t : ℝ) :
    edgeStep μ m f t = avg μ (fun u => exp (u-m) * f (t-(u-m))) := by
  have h : m ∈ μ.coeff.support := Finsupp.mem_support_iff.mpr b.1.ne'
  simp only [edgeStep,LinearMap.add_apply,off_apply,LinearMap.smul_apply,one_apply_eq_self,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,avg]
  rw [← Finset.sum_erase_add _ _ h]
  simp only [mul_assoc,sub_self,exp_zero,one_mul,sub_zero]

def edgeSlice (A B : EdgeOperator) (k : ℕ) : EdgeOperator :=
  ∑ i ∈ range (k+1), A^i * B^(k-i)

def edgeWeight (p : ℝ) (n k : ℕ) := (n.choose (k+1) : ℝ) * p^(n-(k+1))

def edgeSum (A B : EdgeOperator) (p : ℝ) (n : ℕ) : EdgeOperator :=
  ∑ k ∈ range n, edgeWeight p n k • edgeSlice A B k

theorem edgeSum_apply (A B : EdgeOperator) (p : ℝ) (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    edgeSum A B p n f t = ∑ k ∈ range n, edgeWeight p n k * edgeSlice A B k f t := by
  simp only [edgeSum,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem edgeSlice_zero (A B : EdgeOperator) : edgeSlice A B 0 = 1 := by
  simp [edgeSlice]

theorem edgeSlice_left (A B : EdgeOperator) (k : ℕ) :
    edgeSlice A B (k+1) = A * edgeSlice A B k + B^(k+1) := by
  unfold edgeSlice
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.add_sub_add_right,Nat.sub_zero,pow_zero,one_mul,pow_succ' A,mul_assoc]

theorem edgeSlice_right {A B : EdgeOperator} (h : Commute A B) (k : ℕ) :
    edgeSlice A B (k+1) = B * edgeSlice A B k + A^(k+1) := by
  unfold edgeSlice
  rw [Finset.sum_range_succ,Finset.mul_sum,Nat.sub_self,pow_zero,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have le : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show k+1-i=k-i+1 by omega,pow_succ' B,← mul_assoc,← mul_assoc,(h.pow_left i).eq]

theorem edge_binomial (A : EdgeOperator) (p : ℝ) (n : ℕ) :
    (A + p • (1 : EdgeOperator)) ^ n =
      ∑ j ∈ range (n+1), ((n.choose j : ℝ) * p^(n-j)) • (A^j) := by
  rw [((Commute.one_right A).smul_right p).add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow,one_pow,mul_smul_comm,mul_one,mul_smul,Nat.cast_smul_eq_nsmul,
    ← mul_one (p ^ (n-j) • A ^ j)]
  simp
  rw [(Nat.cast_commute (n.choose j) (A^j)).eq]

theorem edge_expansion {A B : EdgeOperator} (h : Commute A B) (p : ℝ) (n : ℕ) :
    (A + p • (1 : EdgeOperator)) ^ n - (B + p • (1 : EdgeOperator)) ^ n =
      edgeSum A B p n * (A-B) := by
  rw [edge_binomial,edge_binomial,← Finset.sum_sub_distrib,Finset.sum_range_succ',
    pow_zero,pow_zero,sub_self,add_zero,edgeSum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_sub ((n.choose (k+1) : ℝ) * p^(n-(k+1))) (A^(k+1)) (B^(k+1)),
    smul_mul_assoc,← h.geom_sum₂_mul (k+1)]
  simp only [edgeWeight,edgeSlice,Nat.add_sub_cancel]

end PowerMajorization
