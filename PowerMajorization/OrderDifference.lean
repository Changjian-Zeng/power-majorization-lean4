import PowerMajorization.OrderTangent

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {μ ν δ : Atoms}

def sample (δ : Atoms) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := avg δ f
  map_add' f g := by simp [avg,mul_add,Finset.sum_add_distrib]
  map_smul' r f := by simp [avg,Finset.mul_sum,mul_left_comm]

theorem sample_congr (δ : Atoms) (f g : ℝ → ℝ) (h : ∀ x ∈ δ.coeff.support, f x = g x) :
    sample δ f = sample δ g := Finset.sum_congr rfl fun x hx => congrArg _ (h x hx)

theorem sample_zero (δ : Atoms) : sample δ 1 = moment δ 0 := by
  simp [sample,moment,avg]

theorem sample_one (δ : Atoms) : sample δ exp = moment δ 1 := by
  simp [sample,moment,avg]

theorem overlap_at_first (δ : Atoms) {x : ℝ} (h : ∀ y ∈ δ.coeff.support, x ≤ y) :
    overlap δ x = exp x * sample δ 1 := by
  change sample δ (clip x) = _
  rw [← smul_eq_mul,← map_smul]
  exact sample_congr δ _ _ fun y hy => by
    simp [clip,min_eq_left (exp_le_exp.mpr (h y hy))]

theorem overlap_at_second (δ : Atoms) {x y : ℝ} (hx : x ∈ δ.coeff.support)
    (lt : x < y) (h : ∀ z ∈ δ.coeff.support, z ≠ x → y ≤ z) :
    overlap δ y = exp y * sample δ 1 + δ.coeff x * (exp x - exp y) := by
  have e : overlap δ y - exp y * sample δ 1 = δ.coeff x * (exp x - exp y) := by
    change avg δ (clip y) - exp y * avg δ 1 = _
    unfold avg
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_eq_single x]
    · simp only [clip,min_eq_right (exp_le_exp.mpr lt.le),Pi.one_apply]
      ring
    · intro z hz ne
      simp only [clip,min_eq_left (exp_le_exp.mpr (h z hz ne)),Pi.one_apply]
      ring
    · exact fun hn => False.elim (hn hx)
  exact by linarith

theorem overlap_strict (hne : δ ≠ 0) (h : ∀ x, 0 ≤ overlap δ x) :
    ∃ x ∈ δ.coeff.support, 0 < overlap δ x := by
  have ne : δ.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun e => hne (by ext i; simp [e]))
  let x := δ.coeff.support.min' ne
  have hx : x ∈ δ.coeff.support := Finset.min'_mem _ _
  have lo : ∀ y ∈ δ.coeff.support, x ≤ y := fun y hy => Finset.min'_le _ y hy
  by_contra! bad
  have ze (y : ℝ) (hy : y ∈ δ.coeff.support) := le_antisymm (bad y hy) (h y)
  have z := ze x hx
  rw [overlap_at_first δ lo] at z
  have tot := (mul_eq_zero.mp z).resolve_left (exp_pos _).ne'
  have nx := Finsupp.mem_support_iff.mp hx
  by_cases ht : (δ.coeff.support.erase x).Nonempty
  · let y := (δ.coeff.support.erase x).min' ht
    have hy := Finset.mem_erase.mp ((δ.coeff.support.erase x).min'_mem ht)
    have lt : x < y := lt_of_le_of_ne (lo y hy.2) hy.1.symm
    have hi : ∀ z ∈ δ.coeff.support, z ≠ x → y ≤ z :=
      fun z hz ne => Finset.min'_le _ z (Finset.mem_erase.mpr ⟨ne,hz⟩)
    have e := ze y hy.2
    rw [overlap_at_second δ hx lt hi,tot,mul_zero,zero_add] at e
    exact mul_ne_zero nx (sub_ne_zero.mpr (exp_lt_exp.mpr lt).ne) e
  change avg δ 1 = 0 at tot
  unfold avg at tot
  rw [Finset.sum_eq_single x] at tot
  · exact nx (by simpa using tot)
  · exact fun z hz ne => False.elim (ht ⟨z,Finset.mem_erase.mpr ⟨ne,hz⟩⟩)
  · exact fun hn => False.elim (hn hx)

theorem ordered_mass (hne : δ ≠ 0) (h : ∀ x, 0 ≤ overlap δ x) : 0 ≤ sample δ 1 := by
  obtain ⟨x,hx,_⟩ := overlap_strict hne h
  have ne : δ.coeff.support.Nonempty := ⟨x,hx⟩
  have lo : ∀ y ∈ δ.coeff.support, δ.coeff.support.min' ne ≤ y :=
    fun y hy => Finset.min'_le _ y hy
  have p := h (δ.coeff.support.min' ne)
  rw [overlap_at_first δ lo] at p
  exact nonneg_of_mul_nonneg_right p (exp_pos _)

theorem strict_sample (hne : δ ≠ 0) (h : ∀ x, 0 ≤ overlap δ x)
    {f m : ℝ → ℝ} (ht : Tangents f m) (hl : ∀ x, 0 ≤ (f x - m x * exp x) * sample δ 1)
    (hr : ∀ x, 0 < m x ∨ sample δ exp = 0) : 0 < avg δ f :=
  tangent_positive (sample δ) ht h hl hr _ (sample_congr δ) (overlap_strict hne h)

end PowerMajorization
