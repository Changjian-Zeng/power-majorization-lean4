import PowerMajorization.TiltMass

noncomputable section
open Real Filter Set Topology
namespace PowerMajorization
variable {μ ν : Atoms} {s r z : ℝ}

theorem tilt_overlap_lower (hμ : Positive μ) (h0 : μ ≠ 0)
    (hr : r < log (moment μ s) + min z (tiltMean μ s) - s*tiltMean μ s) :
    ∀ᶠ n : ℕ in atTop, exp ((n:ℝ)*r) ≤ overlap (μ^n) ((n:ℝ)*z) := by
  obtain ⟨c,hc,hc'⟩ := exists_between
    (show r - log (moment μ s) < min z (tiltMean μ s) - s*tiltMean μ s by linarith)
  let U := {y : ℝ | c+s*y < min z y}
  have hu : U ∈ 𝓝 (tiltMean μ s) :=
    (isOpen_lt (f := fun y : ℝ => c+s*y) (g := fun y => min z y)
      (by fun_prop) (by fun_prop)).mem_nhds (by dsimp; linarith)
  apply tilt_lower hμ h0 (F := fun n u => min (exp ((n:ℝ)*z)) (exp u))
    (fun _ _ => le_min (exp_pos _).le (exp_pos _).le) (c := c) (by linarith) hu
  filter_upwards with n y hy
  change c+s*y < min z y at hy
  have hn : (0:ℝ) ≤ n := by positivity
  have h : exp ((n:ℝ)*(c+s*y)) ≤ min (exp ((n:ℝ)*z)) (exp ((n:ℝ)*y)) :=
    le_min (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hy.le.trans (min_le_left _ _)) hn))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hy.le.trans (min_le_right _ _)) hn))
  linarith [exp_pos ((n:ℝ)*(c+s*y))]

theorem tilt_put_lower (hμ : Positive μ) (h0 : μ ≠ 0)
    (hz : tiltMean μ s < z) (hr : r < log (moment μ s) + z - s*tiltMean μ s) :
    ∀ᶠ n : ℕ in atTop, exp ((n:ℝ)*r) ≤ put (μ^n) ((n:ℝ)*z) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hz
  obtain ⟨c,hc,hc'⟩ := exists_between
    (show r - log (moment μ s) < z - s*tiltMean μ s by linarith)
  let U := {y : ℝ | c+s*y < z} ∩ Iio b
  have hu : U ∈ 𝓝 (tiltMean μ s) :=
    inter_mem ((isOpen_lt (f := fun y : ℝ => c+s*y) (g := fun _ => z)
      (by fun_prop) continuous_const).mem_nhds (by dsimp; linarith)) (gt_mem_nhds hb)
  apply tilt_lower hμ h0 (F := fun n u => max (exp ((n:ℝ)*z) - exp u) 0)
    (fun _ _ => le_max_right _ _) (c := c) (by linarith) hu
  filter_upwards [tilt_gap hb' 2] with n hn y hy
  have h0 : (0:ℝ) ≤ n := by positivity
  have he : exp ((n:ℝ)*(c+s*y)) ≤ exp ((n:ℝ)*z) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show c+s*y < z from hy.1).le h0)
  have hf : exp ((n:ℝ)*y) ≤ exp ((n:ℝ)*b) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show y < b from hy.2).le h0)
  linarith [le_max_left (exp ((n:ℝ)*z) - exp ((n:ℝ)*y)) 0]

theorem tilt_compare {A B : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (gap : f z < g z) (upper : ∀ n w, A n w ≤ exp ((n:ℝ)*f w))
    (lower : ∀ᶠ w in 𝓝 z, ∀ r < g w, ∀ᶠ n : ℕ in atTop, exp ((n:ℝ)*r) ≤ B n w)
    (mono : ∀ n, Monotone (B n)) :
    ∃ U ∈ 𝓝 z, ∀ᶠ n : ℕ in atTop, ∀ w ∈ U, A n w ≤ B n w := by
  obtain ⟨r,hr,hr'⟩ := exists_between gap
  have hl := (hg.continuousAt.eventually (lt_mem_nhds hr')).and lower
  obtain ⟨v,hv,hrv,hlo⟩ := (eventually_mem_nhdsWithin.and
    (hl.filter_mono (nhdsWithin_le_nhds (s := Iio z)))).exists
  change v < z at hv
  refine ⟨{w | f w < r} ∩ Ioi v,
    inter_mem (hf.continuousAt.preimage_mem_nhds (gt_mem_nhds hr)) (lt_mem_nhds hv),?_⟩
  filter_upwards [hlo r hrv] with n hn w hw
  exact (upper n w).trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show f w < r from hw.1).le (by positivity))).trans (hn.trans
      (mono n (show v < w from hw.2).le)))

theorem tilt_overlap_mono (hμ : Positive μ) (n : ℕ) :
    Monotone (fun w : ℝ => overlap (μ^n) ((n:ℝ)*w)) := by
  intro v w h
  apply avg_mono (hμ.pow n)
  intro u _
  exact min_le_min (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))) le_rfl

theorem tilt_put_mono (hμ : Positive μ) (n : ℕ) :
    Monotone (fun w : ℝ => put (μ^n) ((n:ℝ)*w)) := by
  intro v w h
  apply avg_mono (hμ.pow n)
  intro u _
  exact max_le_max (sub_le_sub (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h (by positivity))) le_rfl) le_rfl

end PowerMajorization
