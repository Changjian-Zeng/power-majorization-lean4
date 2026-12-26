import PowerMajorization.TiltMiddle

noncomputable section
open Real Filter Set Topology
namespace PowerMajorization
variable {μ ν : Atoms} {a m η z s : ℝ}

private theorem tilt_cut (hμ : Positive μ) (hm : Bottom μ m) (hz : m < z) :
    ∃ R : ℝ, R < 0 ∧ tiltRate μ z 0 < tiltRate μ z R := by
  obtain ⟨R,hR⟩ := exists_lt (min 0 ((log (μ.coeff m) - log (moment μ 0))/(z-m)))
  obtain ⟨hr,he⟩ := lt_min_iff.mp hR
  rw [lt_div_iff₀ (sub_pos.mpr hz)] at he
  have hmul : μ.coeff m * exp (R*m) ≤ moment μ R := by
    apply Finset.single_le_sum (f := fun u => μ.coeff u * exp (R*u))
    · exact fun u _ => mul_nonneg (hμ u) (exp_pos _).le
    exact Finsupp.mem_support_iff.mpr hm.1.ne'
  have hlog := Real.log_le_log (mul_pos hm.1 (exp_pos _)) hmul
  rw [Real.log_mul hm.1.ne' (exp_pos _).ne',Real.log_exp] at hlog
  refine ⟨R,hr,?_⟩
  unfold tiltRate
  linarith

private theorem tilt_negative_gap (hν : Positive ν) (hν0 : ν ≠ 0) (ht : LowerTable μ ν)
    (he : moment μ 0 = moment ν 0) (hz : z < tiltMean ν 0) (hs : s ≤ 0) :
    ∃ t : ℝ, t < 0 ∧ tiltRate ν z t < tiltRate μ z s := by
  rcases hs.lt_or_eq with hs'|rfl
  · refine ⟨s,hs',add_lt_add_left ?_ _⟩
    exact Real.log_lt_log (moment_pos hν hν0 s) ((ht.2 he).2 _ hs')
  obtain ⟨t,ht',h⟩ := tilt_left (tilt_rate_deriv z 0 (moment_pos hν hν0 0))
    (sub_pos.mpr hz) (show (-1:ℝ) < 0 by norm_num)
  refine ⟨t,ht'.2,?_⟩
  unfold tiltRate at h ⊢
  rwa [he]

theorem tilt_put_gap (hμ : Positive μ) (hν : Positive ν) (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0)
    (ht : LowerTable μ ν) (he : moment μ 0 = moment ν 0)
    (hm : Bottom μ m) (hl : m < z) (hr : z < tiltMean ν 0) :
    ∃ t : ℝ, t < 0 ∧ ∃ s : ℝ, tiltMean μ s < z ∧
      tiltRate ν z t < log (moment μ s) + z - s * tiltMean μ s := by
  obtain ⟨R,hR,hcut⟩ := tilt_cut hμ hm hl
  obtain ⟨p,hp,hmin,_,_⟩ := tilt_minimum (moment_pos hμ hμ0) z hR.le
  obtain ⟨t,ht',gap⟩ := tilt_negative_gap hν hν0 ht he hr hp.2
  have hnear : ∀ᶠ w in 𝓝 z, tiltRate μ w 0 < tiltRate μ w R :=
    (isOpen_lt (f := fun w => tiltRate μ w 0) (g := fun w => tiltRate μ w R)
      (by unfold tiltRate; fun_prop) (by unfold tiltRate; fun_prop)).mem_nhds hcut
  have hsmall : ∀ᶠ w in 𝓝 z,
      (1-R)*(z-w) < tiltRate μ z p - tiltRate ν z t :=
    (isOpen_lt (f := fun w => (1-R)*(z-w)) (g := fun _ => tiltRate μ z p - tiltRate ν z t)
      (by fun_prop) continuous_const).mem_nhds (by simpa using sub_pos.mpr gap)
  obtain ⟨w,hw,hcut',hw'⟩ := (eventually_mem_nhdsWithin.and
    ((hnear.and hsmall).filter_mono (nhdsWithin_le_nhds (s := Iio z)))).exists
  change w < z at hw
  obtain ⟨s,hs,hmins,hlo,hhi⟩ := tilt_minimum (moment_pos hμ hμ0) w hR.le
  have hRs : R < s := hs.1.lt_of_ne fun e => by
    have h := hmins 0 ⟨hR.le,le_rfl⟩
    rw [← e] at h
    exact hcut'.not_ge h
  have hmean := hlo hRs
  refine ⟨t,ht',s,hmean.trans_lt hw,?_⟩
  have heq : s * tiltMean μ s = s*w := by
    rcases hs.2.lt_or_eq with h|rfl
    · rw [le_antisymm hmean (hhi h)]
    simp
  have he' := hmin s hs
  have hprod := mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hw.le)
  unfold tiltRate at hw' he' ⊢
  linarith

theorem left_put (hμ : Positive μ) (hν : Positive ν) (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0)
    (ht : LowerTable μ ν) (he : moment μ 0 = moment ν 0)
    (hm : Bottom μ m) (hη : 0 < η) (ha : a < slope ν 0 / moment ν 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ Icc (m+η) a,
      put (ν^n) ((n:ℝ)*z) ≤ put (μ^n) ((n:ℝ)*z) := by
  apply tilt_compact isCompact_Icc
  intro z hz
  obtain ⟨t,ht',s,hs,gap⟩ := tilt_put_gap hμ hν hμ0 hν0 ht he hm
    ((lt_add_of_pos_right m hη).trans_le hz.1) (hz.2.trans_lt ha)
  apply tilt_compare
    (A := fun n w => put (ν^n) ((n:ℝ)*w))
    (B := fun n w => put (μ^n) ((n:ℝ)*w))
    (f := fun w => tiltRate ν w t)
    (g := fun w => log (moment μ s) + w - s * tiltMean μ s)
    (by unfold tiltRate; fun_prop) (by fun_prop) gap
    (tilt_put_upper hν hν0 ht'.le) _ (tilt_put_mono hμ)
  filter_upwards [lt_mem_nhds hs] with w hw r hr
  exact tilt_put_lower hμ hμ0 hw hr

end PowerMajorization
