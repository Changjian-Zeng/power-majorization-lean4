import PowerMajorization.OrderVector
import PowerMajorization.BinaryOrder

noncomputable section
namespace PowerMajorization
open Filter

theorem set_order {d : ℕ} (x y : ProbVec d) :
    x.val ∈ PowerMajorizationSet d y ↔
      ∃ n : ℕ, 1 ≤ n ∧ Majorizes (tensorPow x n) (tensorPow y n) := by
  constructor
  · rintro ⟨z,e,h⟩
    have eq : z = x := by cases z; cases x; congr
    exact eq ▸ h
  exact fun h => ⟨x,rfl,h⟩

theorem membership_of_binary (h : BinaryOrderStatement) : MembershipStatement := by
  intro d _ x y
  have H := h (encode y) (encode x)
  simpa only [set_order,majorizes_copies,vector_criterion] using H

theorem power_membership : MembershipStatement := membership_of_binary binary_order

variable {d : ℕ} [NeZero d]

theorem power_eventual (x y : ProbVec d) :
    (∃ n : ℕ, 1 ≤ n ∧ Majorizes (tensorPow x n) (tensorPow y n)) ↔
      ∀ᶠ n : ℕ in atTop, Majorizes (tensorPow x n) (tensorPow y n) := by
  rw [← set_order]
  exact (power_membership x y).1.trans (power_membership x y).2.symm

theorem power_set_from (y : ProbVec d) (k : ℕ) (hk : 1 ≤ k) :
    {v | ∃ x : ProbVec d, x.val = v ∧ ∃ n : ℕ, k ≤ n ∧ Majorizes (tensorPow x n) (tensorPow y n)} =
      PowerMajorizationSet d y := by
  ext v
  constructor
  · rintro ⟨x,e,n,hn,h⟩
    exact ⟨x,e,n,hk.trans hn,h⟩
  rintro ⟨x,e,h⟩
  exact ⟨x,e,exists_of_eventual ((power_eventual x y).mp h) k⟩

theorem power_set_two (y : ProbVec d) :
    {v | ∃ x : ProbVec d, x.val = v ∧ ∃ n : ℕ, 2 ≤ n ∧ Majorizes (tensorPow x n) (tensorPow y n)} =
      PowerMajorizationSet d y := power_set_from y 2 (by decide)

end PowerMajorization
