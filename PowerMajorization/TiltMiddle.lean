import PowerMajorization.TiltLower

noncomputable section
open Real Filter Set Topology
namespace PowerMajorization
variable {μ ν : Atoms} {a b z s : ℝ}

theorem tilt_middle_gap (hμ : Positive μ) (hμ0 : μ ≠ 0) (ht : StrictTable μ ν)
    (ha : moment μ 0 = moment ν 0 → tiltMean μ 0 < z)
    (hb : moment μ 1 = moment ν 1 → z < tiltMean μ 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Icc (0:ℝ) 1, tiltRate μ z t < tiltRate ν z s := by
  have hp := moment_pos hμ hμ0
  have strict : moment μ s < moment ν s → tiltRate μ z s < tiltRate ν z s :=
    fun h => add_lt_add_left (Real.log_lt_log (hp s) h) _
  rcases hs.1.eq_or_lt with rfl|l
  · rcases ht.1.1.lt_or_eq with h|e
    · exact ⟨0,hs,strict h⟩
    obtain ⟨t,ht',hle⟩ := tilt_right (tilt_rate_deriv z 0 (hp 0))
      (sub_neg.mpr (ha e)) zero_lt_one
    refine ⟨t,Ioo_subset_Icc_self ht',?_⟩
    unfold tiltRate at hle ⊢
    rwa [e] at hle
  rcases hs.2.eq_or_lt with rfl|r
  · rcases ht.2.2.1.lt_or_eq with h|e
    · exact ⟨1,hs,strict h⟩
    obtain ⟨t,ht',hle⟩ := tilt_left (tilt_rate_deriv z 1 (hp 1))
      (sub_pos.mpr (hb e)) zero_lt_one
    refine ⟨t,Ioo_subset_Icc_self ht',?_⟩
    unfold tiltRate at hle ⊢
    rwa [e] at hle
  exact ⟨s,hs,strict (ht.2.1 s l r)⟩

private theorem tilt_min_value (hs : s ∈ Icc (0:ℝ) 1)
    (hl : 0 < s → tiltMean ν s ≤ z) (hr : s < 1 → z ≤ tiltMean ν s) :
    tiltRate ν z s = log (moment ν s) + min z (tiltMean ν s) - s * tiltMean ν s := by
  unfold tiltRate
  rcases hs.1.eq_or_lt with rfl|l
  · rw [min_eq_left (hr zero_lt_one)]
    ring
  rcases hs.2.eq_or_lt with rfl|r
  · rw [min_eq_right (hl zero_lt_one)]
    ring
  rw [le_antisymm (hl l) (hr r),min_self]
  ring

theorem middle_overlap (hμ : Positive μ) (hν : Positive ν) (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0)
    (ht : StrictTable μ ν)
    (ha : moment μ 0 = moment ν 0 → slope μ 0 / moment μ 0 < a)
    (hb : moment μ 1 = moment ν 1 → b < slope μ 1 / moment μ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc a b,
      overlap (μ^n) ((n:ℝ)*z) ≤ overlap (ν^n) ((n:ℝ)*z) := by
  apply tilt_compact isCompact_Icc
  intro z hz
  obtain ⟨s,hs,_,hl,hr⟩ := tilt_minimum (moment_pos hν hν0) z zero_le_one
  obtain ⟨t,ht',gap⟩ := tilt_middle_gap hμ hμ0 ht (fun e => (ha e).trans_le hz.1)
    (fun e => hz.2.trans_lt (hb e)) hs
  rw [tilt_min_value hs hl hr] at gap
  apply tilt_compare
    (A := fun n w => overlap (μ^n) ((n:ℝ)*w))
    (B := fun n w => overlap (ν^n) ((n:ℝ)*w))
    (f := fun w => tiltRate μ w t)
    (g := fun w => log (moment ν s) + min w (tiltMean ν s) - s * tiltMean ν s)
    (by unfold tiltRate; fun_prop) (by fun_prop) gap
    (tilt_overlap_upper hμ hμ0 ht') _ (tilt_overlap_mono hν)
  exact Eventually.of_forall fun _ _ h => tilt_overlap_lower hν hν0 h

theorem left_overlap (hμ : Positive μ) (hν : Positive ν) (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0)
    (hp : moment μ 0 < moment ν 0) (ha : a < slope ν 0 / moment ν 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, z ≤ a →
      overlap (μ^n) ((n:ℝ)*z) ≤ overlap (ν^n) ((n:ℝ)*z) := by
  have gap : tiltRate μ a 0 < log (moment ν 0) + min a (tiltMean ν 0) - 0 * tiltMean ν 0 := by
    rw [min_eq_left (show a ≤ tiltMean ν 0 from ha.le),tiltRate,zero_mul,sub_zero,sub_zero,one_mul]
    exact add_lt_add_left (Real.log_lt_log (moment_pos hμ hμ0 0) hp) _
  filter_upwards [tilt_overlap_lower hν hν0 gap] with n hn z hz
  have e : exp ((n:ℝ)*tiltRate μ z 0) =
      exp ((n:ℝ)*(z-a)) * exp ((n:ℝ)*tiltRate μ a 0) := by
    rw [← exp_add]
    unfold tiltRate
    congr 1
    ring
  refine (tilt_overlap_upper hμ hμ0 ⟨le_rfl,zero_le_one⟩ n z).trans ?_
  rw [e]
  refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans ?_
  unfold overlap avg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hν.pow n u)
  rw [mul_min_of_nonneg _ _ (exp_pos _).le,← exp_add,← exp_add]
  apply min_le_min
  · apply exp_le_exp.mpr
    linarith
  · apply exp_le_exp.mpr
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz))

end PowerMajorization
