import PowerMajorization.Core

noncomputable section
open Real Filter Set Topology
namespace PowerMajorization

def tiltMean (μ : Atoms) (s : ℝ) := slope μ s / moment μ s

def tiltRate (μ : Atoms) (z s : ℝ) := log (moment μ s) + (1-s)*z

theorem tilt_moment_deriv (μ : Atoms) (s : ℝ) : HasDerivAt (moment μ) (slope μ s) s := by
  unfold moment slope avg
  apply HasDerivAt.fun_sum
  intro u _
  simpa only [one_mul,mul_comm (exp _) u] using
    ((((hasDerivAt_id' s).mul_const u).exp).const_mul (μ.coeff u))

theorem tilt_rate_deriv {μ : Atoms} (z s : ℝ) (hp : 0 < moment μ s) :
    HasDerivAt (tiltRate μ z) (tiltMean μ s - z) s := by
  have h := ((tilt_moment_deriv μ s).log hp.ne').add
    (((hasDerivAt_id' s).const_sub 1).mul_const z)
  rw [neg_one_mul,← sub_eq_add_neg] at h
  exact h

theorem tilt_right {f : ℝ → ℝ} {s a r : ℝ} (hf : HasDerivAt f a s)
    (ha : a < 0) (hr : s < r) : ∃ t ∈ Ioo s r, f t < f s := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ * (f (s+t) - f s) < 0 :=
    hf.tendsto_slope_zero_right.eventually (gt_mem_nhds ha)
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r-s :=
    (gt_mem_nhds (sub_pos.mpr hr) : Iio (r-s) ∈ 𝓝 (0:ℝ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,⟨hu,he⟩,hu'⟩ := ((eventually_mem_nhdsWithin.and ht).and hu).exists
  change 0 < u at hu
  exact ⟨s+u,⟨by linarith,by linarith⟩,sub_neg.mp (neg_of_mul_neg_right he (by positivity))⟩

theorem tilt_left {f : ℝ → ℝ} {s a l : ℝ} (hf : HasDerivAt f a s)
    (ha : 0 < a) (hl : l < s) : ∃ t ∈ Ioo l s, f t < f s := by
  have ht : ∀ᶠ t in 𝓝[<] (0:ℝ), 0 < t⁻¹ * (f (s+t) - f s) :=
    hf.tendsto_slope_zero_left.eventually (lt_mem_nhds ha)
  have hu : ∀ᶠ t in 𝓝[<] (0:ℝ), l-s < t :=
    (lt_mem_nhds (sub_neg.mpr hl) : Ioi (l-s) ∈ 𝓝 (0:ℝ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,⟨hu,he⟩,hu'⟩ := ((eventually_mem_nhdsWithin.and ht).and hu).exists
  change u < 0 at hu
  refine ⟨s+u,⟨by linarith,by linarith⟩,?_⟩
  by_contra! h
  exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hu.le)
    (sub_nonneg.mpr h))) he

theorem tilt_minimum {μ : Atoms} (hp : ∀ s, 0 < moment μ s) (z : ℝ)
    {l r : ℝ} (hlr : l ≤ r) :
    ∃ s ∈ Icc l r, (∀ t ∈ Icc l r, tiltRate μ z s ≤ tiltRate μ z t) ∧
      (l < s → tiltMean μ s ≤ z) ∧ (s < r → z ≤ tiltMean μ s) := by
  have hc : Continuous (tiltRate μ z) :=
    continuous_iff_continuousAt.mpr fun s => (tilt_rate_deriv z s (hp s)).continuousAt
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr) hc.continuousOn
  refine ⟨s,hs,fun _ ht => hmin ht,?_,?_⟩
  · intro hl
    by_contra! h
    obtain ⟨t,ht,he⟩ := tilt_left (tilt_rate_deriv z s (hp s)) (sub_pos.mpr h) hl
    exact (hmin (show t ∈ Icc l r from ⟨ht.1.le,ht.2.le.trans hs.2⟩)).not_gt he
  · intro hr
    by_contra! h
    obtain ⟨t,ht,he⟩ := tilt_right (tilt_rate_deriv z s (hp s)) (sub_neg.mpr h) hr
    exact (hmin (show t ∈ Icc l r from ⟨hs.1.trans ht.1.le,ht.2.le⟩)).not_gt he

theorem tilt_compact {K : Set ℝ} (hk : IsCompact K) {α : Type} {l : Filter α}
    (P : α → ℝ → Prop)
    (loc : ∀ z ∈ K, ∃ U ∈ 𝓝 z, ∀ᶠ n in l, ∀ w ∈ U, P n w) :
    ∀ᶠ n in l, ∀ z ∈ K, P n z := by
  choose! U hu hev using loc
  obtain ⟨t,ht,cover⟩ := hk.elim_nhds_subcover U hu
  have hall : ∀ᶠ n in l, ∀ z ∈ t, ∀ w ∈ U z, P n w :=
    (t.eventually_all).mpr fun z hz => hev z (ht z hz)
  filter_upwards [hall] with n hn z hz
  obtain ⟨w,hw,hz'⟩ := mem_iUnion₂.mp (cover hz)
  exact hn w hw z hz'

end PowerMajorization
