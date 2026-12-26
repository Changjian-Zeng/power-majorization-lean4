import PowerMajorization.AtomLaws

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def clip (x z : ℝ) := min (exp x) (exp z)

def Tangents (f m : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≠ y → f y < f x + m x * (exp y - exp x)

theorem tangent_pieces (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) {f m : ℝ → ℝ}
    (ht : Tangents f m) (h : ∀ x, 0 ≤ L (clip x))
    (left : ∀ x, 0 ≤ (f x - m x * exp x) * L 1)
    (S : Finset ℝ) (hne : S.Nonempty) :
    ∃ k ∈ S, ∃ g : ℝ → ℝ, (∀ x ∈ S, x ≤ k) ∧
      (∀ x ∈ S, g x + m k * exp x = f x) ∧
      (∀ z, k ≤ z → g z = f k - m k * exp k) ∧
      0 ≤ L g ∧ (L g = 0 → ∀ x ∈ S, x < k → L (clip x) = 0) := by
  induction S using Finset.induction_on_max with
  | empty => simp at hne
  | insert y S lt ih =>
    rcases S.eq_empty_or_nonempty with rfl|hS
    · let c := f y - m y * exp y
      refine ⟨y,by simp,c • 1,by simp,?_,?_,?_,?_⟩
      · simp [c]
      · simp [c]
      · rw [map_smul,smul_eq_mul]
        exact left y
      · simp
    obtain ⟨x,hx,g,upper,onS,tail,pos,eq⟩ := ih hS
    have hxy := lt x hx
    have hgap := sub_pos.mpr (exp_lt_exp.mpr hxy)
    let t := (f y - f x)/(exp y-exp x)
    have hl : 0 < m x-t := sub_pos.mpr ((div_lt_iff₀ hgap).mpr (by linarith [ht x y hxy.ne]))
    have hr : 0 < t-m y := sub_pos.mpr ((lt_div_iff₀ hgap).mpr (by nlinarith [ht y x hxy.ne']))
    let G := g + (m x-t) • clip x + (t-m y) • clip y
    have ev : L G = L g + (m x-t)*L (clip x) + (t-m y)*L (clip y) := by
      simp [G]
    have atTop (z : ℝ) (hz : y ≤ z) : G z = f y - m y * exp y := by
      have e : t * (exp y-exp x) = f y - f x := div_mul_cancel₀ _ hgap.ne'
      have hxz := hxy.le.trans hz
      simp only [G,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tail z hxz,clip,
        min_eq_left (exp_le_exp.mpr hxz),min_eq_left (exp_le_exp.mpr hz)]
      nlinarith
    refine ⟨y,Finset.mem_insert_self _ _,G,?_,?_,atTop,?_,?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact le_rfl
      exact (lt z h).le
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|h
      · rw [atTop z le_rfl,sub_add_cancel]
      simp only [G,Pi.add_apply,Pi.smul_apply,smul_eq_mul,clip,
        min_eq_right (exp_le_exp.mpr (upper z h)), min_eq_right (exp_le_exp.mpr (lt z h).le)]
      nlinarith [onS z h]
    · rw [ev]
      exact add_nonneg (add_nonneg pos (mul_nonneg hl.le (h x))) (mul_nonneg hr.le (h y))
    · intro e z hz hz'
      rw [ev] at e
      have p := mul_nonneg hl.le (h x)
      have q := mul_nonneg hr.le (h y)
      have hs := (Finset.mem_insert.mp hz).resolve_left hz'.ne
      rcases (upper z hs).eq_or_lt with rfl|h'
      · exact (mul_eq_zero.mp (show (m z-t)*L (clip z) = 0 from by linarith)).resolve_left hl.ne'
      exact eq (by linarith) z hs h'

theorem tangent_positive (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) {f m : ℝ → ℝ}
    (ht : Tangents f m) (h : ∀ x, 0 ≤ L (clip x))
    (left : ∀ x, 0 ≤ (f x - m x * exp x) * L 1)
    (right : ∀ x, 0 < m x ∨ L exp = 0)
    (S : Finset ℝ) (hc : ∀ g j : ℝ → ℝ, (∀ x ∈ S, g x = j x) → L g = L j)
    (strict : ∃ x ∈ S, 0 < L (clip x)) : 0 < L f := by
  obtain ⟨z,hz,pos⟩ := strict
  obtain ⟨k,_,g,upper,onS,_,nn,eq⟩ := tangent_pieces L ht h left S ⟨z,hz⟩
  have hk : L (clip k) = L exp := hc _ _ fun x hx => min_eq_right (exp_le_exp.mpr (upper x hx))
  have ef : L f = L g + m k * L exp := by
    rw [← smul_eq_mul,← map_smul,← map_add]
    exact hc _ _ fun x hx => (onS x hx).symm
  have nn' : 0 ≤ m k * L exp := by
    rcases right k with hm|hm
    · exact mul_nonneg hm.le ((h k).trans_eq hk)
    · rw [hm,mul_zero]
  rw [ef]
  rcases (upper z hz).eq_or_lt with rfl|lt
  · rw [hk] at pos
    exact add_pos_of_nonneg_of_pos nn (mul_pos ((right z).resolve_right pos.ne') pos)
  exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne nn (fun e => pos.ne' (eq e.symm z hz lt))) nn'

end PowerMajorization
