import PowerMajorization.TiltRate

noncomputable section
namespace PowerMajorization
open Real Set
variable {d : ℕ} {x y : ProbVec d}

theorem supportCount_full_iff : supportCount x = d ↔ ∀ i, 0 < x i := by
  simpa only [supportCount,Finset.card_univ,Fintype.card_fin,Finset.mem_univ,
    forall_true_left] using (Finset.card_filter_eq_iff (s := Finset.univ) (p := fun i => 0 < x i))

theorem supportCount_bound (x : ProbVec d) : supportCount x ≤ d := by
  simpa only [supportCount,Finset.card_univ,Fintype.card_fin] using
    Finset.card_filter_le Finset.univ (fun i => 0 < x i)

theorem powerSum_eq_sum_of_pos (x : ProbVec d) {s : ℝ} (hs : 0 < s) :
    powerSum x s = ∑ i, x i ^ s := by
  apply Finset.sum_congr rfl
  intro i _
  split
  · rfl
  · next h =>
    rw [le_antisymm (not_lt.mp h) (x.nonneg i),Real.zero_rpow hs.ne']

theorem powerSum_eq_sum_of_full (hx : ∀ i, 0 < x i) (s : ℝ) :
    powerSum x s = ∑ i, x i ^ s := by
  simp [powerSum,hx]

theorem powerSum_at_one (x : ProbVec d) : powerSum x 1 = 1 := by
  rw [powerSum_eq_sum_of_pos _ zero_lt_one]
  simpa only [Real.rpow_one] using x.total

theorem powerSum_at_zero (x : ProbVec d) : powerSum x 0 = (supportCount x:ℝ) := by
  simp [powerSum,supportCount]

private theorem powerSum_deriv (x : ProbVec d) (s : ℝ) :
    HasDerivAt (powerSum x) (∑ i, x i ^ s * log (x i)) s := by
  unfold powerSum
  apply HasDerivAt.fun_sum
  intro i _
  rcases (x.nonneg i).eq_or_lt with h|h
  · simpa only [← h,lt_self_iff_false,ite_false,Real.log_zero,mul_zero] using
      (hasDerivAt_const s (0:ℝ))
  · simp only [h,ite_true,Real.rpow_def_of_pos h]
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (log (x i))).exp

theorem powerSum_deriv_one (x : ProbVec d) : HasDerivAt (powerSum x) (-entropy x) 1 := by
  simpa only [Real.rpow_one,entropy,neg_neg] using powerSum_deriv x 1

theorem powerSum_deriv_zero (x : ProbVec d) : HasDerivAt (powerSum x) (logSum x) 0 := by
  simpa only [Real.rpow_zero,one_mul,logSum] using powerSum_deriv x 0

theorem weak_entropy (h : WeakTest x y) : entropy y ≤ entropy x := by
  by_contra! hcontra
  have hd := (powerSum_deriv_one x).sub (powerSum_deriv_one y)
  obtain ⟨s,hs,he⟩ := tilt_left hd (by linarith) zero_lt_one
  simp only [Pi.sub_apply,powerSum_at_one,sub_self] at he
  exact (sub_nonneg.mpr (h.1 s hs.1 hs.2)).not_gt he

theorem weak_logSum (h : WeakTest x y) (he : supportCount y = supportCount x) :
    logSum y ≤ logSum x := by
  by_contra! hcontra
  have hd := (powerSum_deriv_zero x).sub (powerSum_deriv_zero y)
  obtain ⟨s,hs,hf⟩ := tilt_right hd (sub_neg.mpr hcontra) zero_lt_one
  simp only [Pi.sub_apply,powerSum_at_zero,he,sub_self] at hf
  exact (sub_nonneg.mpr (h.1 s hs.1 hs.2)).not_gt hf

end PowerMajorization
