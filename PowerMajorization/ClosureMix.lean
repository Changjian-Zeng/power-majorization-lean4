import PowerMajorization.ClosurePower

noncomputable section
namespace PowerMajorization
open Real Set
variable {d : ℕ} [NeZero d] {x y : ProbVec d} {S : Set ℝ} {f : ℝ → ℝ}

theorem strict_negative_power {s : ℝ} (hs : s < 0) :
    StrictConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ => x ^ s) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  have h := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [rpow_def_of_pos (by positivity),rpow_def_of_pos hx,rpow_def_of_pos hy]
  have hl : log (a*x+b*y)*s < a*(log x*s) + b*(log y*s) := by
    linarith [mul_lt_mul_of_neg_right h hs]
  exact (Real.exp_lt_exp.mpr hl).trans_le (strictConvexOn_exp.convexOn.2
    (mem_univ (log x*s)) (mem_univ (log y*s)) ha.le hb.le hab)

private theorem closure_uniform_weights (d : ℕ) [NeZero d] :
    ∑ _ : Fin d, (d:ℝ)⁻¹ = 1 := by
  simp [NeZero.ne d]

omit [NeZero d] in
private theorem closure_uniform_center (x : ProbVec d) :
    ∑ i, (d:ℝ)⁻¹ • x i = (d:ℝ)⁻¹ := by
  simp only [smul_eq_mul,← Finset.mul_sum,x.total,mul_one]

theorem strict_uniform_value (hf : StrictConvexOn ℝ S f) (hy : ∀ i, y i ∈ S)
    (hne : ¬∀ i, y i = (d:ℝ)⁻¹) :
    (∑ _ : Fin d, f (d:ℝ)⁻¹) < ∑ i, f (y i) := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hp : ∃ i ∈ (Finset.univ : Finset (Fin d)), ∃ j ∈ (Finset.univ : Finset (Fin d)),
      y i ≠ y j := by
    by_contra! h
    apply hne
    intro i
    have he := y.total
    rw [show y.val = (fun _ => y i) from funext (fun j =>
      h _ (Finset.mem_univ j) _ (Finset.mem_univ i))] at he
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    exact mul_left_cancel₀ hd.ne' (he.trans (mul_inv_cancel₀ hd.ne').symm)
  have h := hf.map_sum_lt (w := fun _ : Fin d => (d:ℝ)⁻¹)
    (fun _ _ => by positivity) (closure_uniform_weights d) (fun _ _ => hy _) hp
  rw [closure_uniform_center] at h
  simp only [smul_eq_mul,← Finset.mul_sum] at h
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_lt_mul_of_pos_left h hd).trans_eq (by rw [← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul])

theorem strict_mix_value (hf : StrictConvexOn ℝ S f) (hx : ∀ i, x i ∈ S)
    (hy : ∀ i, y i ∈ S) (hle : ∑ i, f (x i) ≤ ∑ i, f (y i))
    (hne : ¬∀ i, y i = (d:ℝ)⁻¹) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {v : ProbVec d} (hv : ∀ i, v i = (1-t)*x i + t*(d:ℝ)⁻¹) :
    ∑ i, f (v i) < ∑ i, f (y i) := by
  have hu : (d:ℝ)⁻¹ ∈ S := by
    rw [← closure_uniform_center y]
    exact hf.1.sum_mem (fun _ _ => by positivity) (closure_uniform_weights d) (fun _ _ => hy _)
  have hpoint (i : Fin d) :
      f (v i) ≤ (1-t)*f (x i) + t*f (d:ℝ)⁻¹ := by
    rw [hv]
    exact hf.convexOn.2 (hx i) hu (sub_nonneg.mpr ht'.le) ht.le (by ring)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  have hstrict := strict_uniform_value hf hy hne
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  exact hsum.trans_lt ((add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ht'.le)) (mul_lt_mul_of_pos_left hstrict ht)).trans_eq (by ring))

theorem weak_uniform_equal (h : WeakTest x y) (hy : ∀ i, y i = (d:ℝ)⁻¹) :
    ∀ i, x i = y i := by
  by_cases hx : ∀ i, x i = (d:ℝ)⁻¹
  · exact fun i => (hx i).trans (hy i).symm
  have hs : (1:ℝ) < 2 := by norm_num
  have he := h.2.1 2 hs
  rw [powerSum_eq_sum_of_pos _ (zero_lt_one.trans hs),
    powerSum_eq_sum_of_pos _ (zero_lt_one.trans hs)] at he
  simp_rw [hy] at he
  exact False.elim ((strict_uniform_value (strictConvexOn_rpow hs)
    (fun i => x.nonneg i) hx).not_ge he)

end PowerMajorization
