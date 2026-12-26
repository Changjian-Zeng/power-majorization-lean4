import PowerMajorization.Distribution

noncomputable section
namespace PowerMajorization
open Real AddMonoidAlgebra
variable {α : Type} [Fintype α] {β : α → Type} [∀ i, Fintype (β i)]

def tagLaw (θ : Law α) (p : ∀ i, Law (β i)) : Law (Σ i, β i) where
  val a := θ a.1 * p a.1 a.2
  nonneg a := mul_nonneg (θ.nonneg _) ((p _).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,(p _).total,mul_one]
    exact θ.total

def tagged (θ : Law α) (X : ∀ i, BinaryClassicalExp (β i)) :
    BinaryClassicalExp (Σ i, β i) :=
  ⟨tagLaw θ (fun i => (X i).p),tagLaw θ (fun i => (X i).q)⟩

theorem flip_tagged (θ : Law α) (X : ∀ i, BinaryClassicalExp (β i)) :
    flip (tagged θ X) = tagged θ (fun i => flip (X i)) := rfl

theorem atom_scale {r p q : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    atom (r*p) (r*q) = r • atom p q := by
  rw [atom_mul hr hr hp hq]
  rcases hr.eq_or_lt with rfl|hr
  · simp [atom]
  have h : atom r r = r • (1:Atoms) := by
    change atom r r = r • (single (0:ℝ) (1:ℝ))
    simp [atom,hr,div_self hr.ne']
  rw [h,smul_mul_assoc,one_mul]

theorem law_tagged (θ : Law α) (X : ∀ i, BinaryClassicalExp (β i)) :
    law (tagged θ X) = ∑ i, θ i • law (X i) := by
  unfold law
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    atom_scale (θ.nonneg i) ((X i).p.nonneg j) ((X i).q.nonneg j)

end PowerMajorization