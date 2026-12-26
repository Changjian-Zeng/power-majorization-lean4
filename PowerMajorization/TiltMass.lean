import PowerMajorization.TiltRate
import PowerMajorization.AtomLaws

noncomputable section
open Real Filter Set Topology
namespace PowerMajorization
variable {μ ν : Atoms} {s r z : ℝ}

theorem tilt_gap {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * exp ((n:ℝ)*a) ≤ exp ((n:ℝ)*b) := by
  have hlim : Tendsto (fun n : ℕ => exp ((n:ℝ)*(b-a))) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr h))
  filter_upwards [hlim.eventually (eventually_ge_atTop C)] with n hn
  change C ≤ exp ((n:ℝ)*(b-a)) at hn
  rw [mul_sub,exp_sub] at hn
  exact (le_div_iff₀ (exp_pos _)).mp hn

private theorem tilt_sum (μ : Atoms) (f g : ℝ → ℝ) :
    avg μ (fun u => f u + g u) = avg μ f + avg μ g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

private theorem tilt_const (μ : Atoms) (c : ℝ) (f : ℝ → ℝ) :
    avg μ (fun u => c * f u) = c * avg μ f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tilt_mass (hμ : Positive μ) (h0 : μ ≠ 0) (n : ℕ) (c s : ℝ) :
    avg (μ^n) (fun u => exp ((n:ℝ)*c + s*u)) =
      exp ((n:ℝ)*(c+log (moment μ s))) := by
  simp only [exp_add]
  rw [tilt_const,show avg (μ^n) (fun u => exp (s*u)) = moment (μ^n) s from rfl,
    moment_pow,mul_add,exp_add,exp_nat_mul (log _),exp_log (moment_pos hμ h0 s)]

theorem tilt_overlap_upper (hμ : Positive μ) (h0 : μ ≠ 0)
    (hs : s ∈ Icc (0:ℝ) 1) (n : ℕ) (z : ℝ) :
    overlap (μ^n) ((n:ℝ)*z) ≤ exp ((n:ℝ)*tiltRate μ z s) := by
  rw [tiltRate,add_comm (log _),← tilt_mass hμ h0]
  apply avg_mono (hμ.pow n)
  intro u _
  rcases le_total ((n:ℝ)*z) u with h|h
  · apply (min_le_left _ _).trans
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr h)])
  · apply (min_le_right _ _).trans
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h)])

theorem tilt_put_upper (hμ : Positive μ) (h0 : μ ≠ 0)
    (hs : s ≤ 0) (n : ℕ) (z : ℝ) :
    put (μ^n) ((n:ℝ)*z) ≤ exp ((n:ℝ)*tiltRate μ z s) := by
  rw [tiltRate,add_comm (log _),← tilt_mass hμ h0]
  apply avg_mono (hμ.pow n)
  intro u _
  refine max_le ?_ (exp_pos _).le
  rcases le_total ((n:ℝ)*z) u with h|h
  · exact (sub_nonpos.mpr (exp_le_exp.mpr h)).trans (exp_pos _).le
  · apply (sub_le_self _ (exp_pos u).le).trans
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr h)])

theorem tilt_lower (hμ : Positive μ) (h0 : μ ≠ 0)
    {F : ℕ → ℝ → ℝ} (hf : ∀ n u, 0 ≤ F n u) {c : ℝ} (hr : r < c + log (moment μ s))
    {U : Set ℝ} (hu : U ∈ 𝓝 (tiltMean μ s))
    (hcore : ∀ᶠ n : ℕ in atTop, ∀ y ∈ U, exp ((n:ℝ)*(c+s*y)) ≤ 2 * F n ((n:ℝ)*y)) :
    ∀ᶠ n : ℕ in atTop, exp ((n:ℝ)*r) ≤ avg (μ^n) (F n) := by
  obtain ⟨l,b,⟨hl,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have hp := moment_pos hμ h0 s
  obtain ⟨p,⟨_,hp'⟩,hpL⟩ := tilt_left (tilt_rate_deriv l s hp) (sub_pos.mpr hl)
    (show s-1 < s by linarith)
  obtain ⟨q,⟨hq',_⟩,hqL⟩ := tilt_right (tilt_rate_deriv b s hp) (sub_neg.mpr hb)
    (show s < s+1 by linarith)
  let A := c + (s-p)*l
  let B := c + (s-q)*b
  have hA : A + log (moment μ p) < c + log (moment μ s) := by
    unfold tiltRate at hpL
    unfold A
    linarith
  have hB : B + log (moment μ q) < c + log (moment μ s) := by
    unfold tiltRate at hqL
    unfold B
    linarith
  filter_upwards [tilt_gap hA 4,tilt_gap hB 4,tilt_gap hr 4,hcore,
    eventually_gt_atTop 0] with n h₁ h₂ h₃ hcen hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hpoint (u : ℝ) :
      exp ((n:ℝ)*c + s*u) ≤ 2 * F n u + exp ((n:ℝ)*A + p*u) + exp ((n:ℝ)*B + q*u) := by
    have hf' : 0 ≤ 2 * F n u := by have := hf n u; positivity
    by_cases hleft : u ≤ (n:ℝ)*l
    · have e : exp ((n:ℝ)*c + s*u) ≤ exp ((n:ℝ)*A + p*u) := by
        apply exp_le_exp.mpr
        unfold A
        nlinarith [mul_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr hleft)]
      linarith [exp_pos ((n:ℝ)*B + q*u)]
    by_cases hright : (n:ℝ)*b ≤ u
    · have e : exp ((n:ℝ)*c + s*u) ≤ exp ((n:ℝ)*B + q*u) := by
        apply exp_le_exp.mpr
        unfold B
        nlinarith [mul_nonneg (sub_nonneg.mpr hq'.le) (sub_nonneg.mpr hright)]
      linarith [exp_pos ((n:ℝ)*A + p*u)]
    have hy : u / (n:ℝ) ∈ Ioo l b := by
      rw [mem_Ioo,lt_div_iff₀ hn',div_lt_iff₀ hn',mul_comm l,mul_comm b]
      exact ⟨not_le.mp hleft,not_le.mp hright⟩
    have e := hcen _ (hsub hy)
    rw [mul_add,mul_left_comm (n:ℝ) s,mul_div_cancel₀ _ hn'.ne'] at e
    linarith [exp_pos ((n:ℝ)*A + p*u),exp_pos ((n:ℝ)*B + q*u)]
  have his := avg_mono (hμ.pow n) (g := fun u =>
    2 * F n u + exp ((n:ℝ)*A + p*u) + exp ((n:ℝ)*B + q*u))
    (f := fun u => exp ((n:ℝ)*c + s*u)) (fun u _ => hpoint u)
  rw [tilt_sum,tilt_sum,tilt_const,tilt_mass hμ h0,tilt_mass hμ h0,
    tilt_mass hμ h0] at his
  linarith

end PowerMajorization
