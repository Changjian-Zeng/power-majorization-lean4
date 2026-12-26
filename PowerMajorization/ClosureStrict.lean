import PowerMajorization.ClosureMix

noncomputable section
namespace PowerMajorization
open Real Set
variable {d : ℕ} [NeZero d] {x y v : ProbVec d} {t : ℝ}

private theorem mix_pos (ht : 0 < t) (ht' : t < 1)
    (hv : ∀ i, v i = (1-t)*x i + t*(d:ℝ)⁻¹) : ∀ i, 0 < v i := by
  intro i
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [hv]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (x.nonneg i))
    (mul_pos ht (inv_pos.mpr hd))

theorem strict_mix_test (h : WeakTest x y) (hny : ¬∀ i, y i = (d:ℝ)⁻¹)
    (ht : 0 < t) (ht' : t < 1) (hv : ∀ i, v i = (1-t)*x i + t*(d:ℝ)⁻¹)
    (hl : LeftTest (law (encode y)) (law (encode v)))
    (hr : LeftTest (law (flip (encode y))) (law (flip (encode v)))) :
    VectorTest v y := by
  have hpos := mix_pos ht ht' hv
  have hfull := supportCount_full_iff.mpr hpos
  refine Or.inr ⟨(supportCount_bound y).trans_eq hfull.symm,?_,?_,?_,?_,hl,hr⟩
  · intro s hs hs'
    have he := h.1 s hs hs'
    rw [powerSum_eq_sum_of_pos _ hs,powerSum_eq_sum_of_pos _ hs] at he ⊢
    have hs0 := (Real.strictConcaveOn_rpow hs hs').neg
    have hle : ∑ i, -(x i ^ s) ≤ ∑ i, -(y i ^ s) := by
      rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib]
      exact neg_le_neg he
    have hstrict := strict_mix_value hs0 (fun i => x.nonneg i) (fun i => y.nonneg i)
      hle hny ht ht' hv
    simpa only [Pi.neg_apply,Finset.sum_neg_distrib,neg_lt_neg_iff] using hstrict
  · intro s hs
    have he := h.2.1 s hs
    have hs' := zero_lt_one.trans hs
    rw [powerSum_eq_sum_of_pos _ hs',powerSum_eq_sum_of_pos _ hs'] at he ⊢
    exact strict_mix_value (strictConvexOn_rpow hs) (fun i => x.nonneg i)
      (fun i => y.nonneg i) he hny ht ht' hv
  · have he := weak_entropy h
    unfold entropy at he ⊢
    rw [neg_le_neg_iff] at he
    rw [neg_lt_neg_iff]
    exact strict_mix_value Real.strictConvexOn_mul_log (fun i => x.nonneg i)
      (fun i => y.nonneg i) he hny ht ht' hv
  · intro hsame
    have hy := supportCount_full_iff.mp (hsame.trans hfull)
    obtain ⟨hx,hle⟩ := h.2.2 hy
    constructor
    · have he := weak_logSum h ((hsame.trans hfull).trans (supportCount_full_iff.mpr hx).symm)
      have hn : ∑ i, -log (x i) ≤ ∑ i, -log (y i) := by
        rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib]
        exact neg_le_neg he
      have hstrict := strict_mix_value strictConcaveOn_log_Ioi.neg hx hy hn hny ht ht' hv
      simpa only [Pi.neg_apply,Finset.sum_neg_distrib,neg_lt_neg_iff,logSum] using hstrict
    · intro s hs
      have he := hle s hs
      rw [powerSum_eq_sum_of_full hx,powerSum_eq_sum_of_full hy] at he
      rw [powerSum_eq_sum_of_full hpos,powerSum_eq_sum_of_full hy]
      exact strict_mix_value (strict_negative_power hs) hx hy he hny ht ht' hv

def uniformMix (x : ProbVec d) {t : ℝ} (ht : 0 < t) (ht' : t < 1) : ProbVec d where
  val i := (1-t)*x i + t*(d:ℝ)⁻¹
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (x.nonneg i))
    (mul_nonneg ht.le (by positivity))
  total := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,x.total]
    have he : (∑ _ : Fin d, (d:ℝ)⁻¹) = 1 := by simp [NeZero.ne d]
    rw [he]
    ring

end PowerMajorization
