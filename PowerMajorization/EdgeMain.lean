import PowerMajorization.EdgeAbsorb
import PowerMajorization.Repair

noncomputable section
namespace PowerMajorization
open Module Filter Finset Real

variable {μ ν : Atoms} {m : ℝ}

theorem edge_absorb_finite (hμ : Positive μ) (hν : Positive ν) (bμ : Bottom μ m)
    (bν : Bottom ν m) (T : Finset ℝ) (hs : ∀ s ∈ T, 0 < s ∧ s ∈ Steps μ ν m)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) (hz : ∀ t, t ≤ m → f t = 0)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, t ≤ m + n*η →
      C * (∑ s ∈ T, edgeSum (off μ m) (off ν m) (μ.coeff m) n (fun y => f (y-s)) t) ≤
        edgeSum (off μ m) (off ν m) (μ.coeff m) n f t := by
  induction T using Finset.induction_on generalizing C with
  | empty =>
    obtain ⟨δ,hd,ha,hb⟩ := common_path hμ hν bμ bν
    refine ⟨1,one_pos,Eventually.of_forall fun n t _ => ?_⟩
    rw [Finset.sum_empty,mul_zero]
    exact (ha.total hb hd.le bμ.1.le n).nonneg hf t
  | @insert s T h ih =>
    obtain ⟨pos,step⟩ := hs _ (Finset.mem_insert_self s T)
    have hn : 0 ≤ 2*C := by positivity
    obtain ⟨η,hη,g⟩ := edge_absorb_step hμ hν bμ bν pos step (2*C) hn
    obtain ⟨θ,hθ,k⟩ := ih (fun u hu => hs _ (Finset.mem_insert_of_mem hu)) (2*C) hn
    refine ⟨min η θ,lt_min hη hθ,?_⟩
    filter_upwards [g,k] with n gn kn t ht
    have a := gn f hf hz t
      (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)) _))
    have b := kn t
      (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)) _))
    rw [Finset.sum_insert h]
    linarith

theorem common_edge (hμ : Positive μ) (hν : Positive ν) (bμ : Bottom μ m) (bν : Bottom ν m)
    (eq : μ.coeff m = ν.coeff m) (h0 : moment μ 0 = moment ν 0)
    (h1 : moment μ 1 ≤ moment ν 1) (test : LeftTest μ ν) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, t ≤ (n:ℝ)*(m+η) →
      put (ν^n) t ≤ put (μ^n) t := by
  obtain ⟨T,hs,C,hC,rep⟩ := finite_repair hμ hν bμ bν eq h0 h1 test
  let f := fun t => max (put μ t - put ν t) 0
  let g := fun t => max (put ν t - put μ t) 0
  have hf : ∀ t, 0 ≤ f t := fun _ => le_max_right _ _
  have hz : ∀ t, t ≤ m → f t = 0 := by
    intro t ht
    simp [f,put_low bμ ht,put_low bν ht]
  have split : put μ - put ν = f - g := by
    ext x
    simp only [f,g,Pi.sub_apply]
    rcases le_total (put μ x) (put ν x) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),zero_sub,neg_sub]
    rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
  obtain ⟨η,hη,h⟩ := edge_absorb_finite hμ hν bμ bν T hs f hf hz C hC
  obtain ⟨δ,hd,ha,hb⟩ := common_path hμ hν bμ bν
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with n hn t ht
  have point : ∀ y, g y ≤ (C • ∑ s ∈ T, fun x => f (x-s)) y := by
    intro y
    rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    exact rep y
  have le := (ha.total hb hd.le bμ.1.le n).mono point (m+(t-n*m))
  rw [map_smul,map_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply] at le
  have cmp := le.trans (hn _ (by linarith))
  have diff := edge_difference bμ bν eq n (t-n*m)
  rw [add_sub_cancel,split,map_sub,Pi.sub_apply] at diff
  exact sub_nonneg.mp (diff.ge.trans' (mul_nonneg (exp_pos _).le (sub_nonneg.mpr cmp)))

end PowerMajorization
