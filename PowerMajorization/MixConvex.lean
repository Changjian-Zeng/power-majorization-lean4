import PowerMajorization.MixChannels
import PowerMajorization.OrderEncoding

noncomputable section
namespace PowerMajorization
open Filter Finset

variable {α κ : Type} [Fintype α] [Fintype κ] {d : ℕ} [NeZero d]

theorem law_of_values {p q : Law κ} (e : p.val = q.val) : p = q := by
  cases p
  cases q
  congr

theorem mix_constant (θ : Law α) (p : Law κ) : mixVector θ (fun _ => p) = p := by
  apply law_of_values
  funext j
  exact mix_same θ (p j)

theorem mix_encode (θ : Law α) (x : α → ProbVec d) :
    mixExperiment θ (fun i => encode (x i)) = encode (mixVector θ x) := by
  simp only [mixExperiment,encode,mix_constant]

theorem finite_power_convex (θ : Law α) (x : α → ProbVec d) (y : ProbVec d)
    (h : ∀ i, 0 < θ i → (x i).val ∈ PowerMajorizationSet d y) :
    (mixVector θ x).val ∈ PowerMajorizationSet d y ∧
      ∀ᶠ n : ℕ in atTop, Majorizes (tensorPow (mixVector θ x) n) (tensorPow y n) := by
  have powers (i : α) (hi : 0 < θ i) :
      ∃ n : ℕ, 1 ≤ n ∧ Converts (copies (encode y) n) (copies (encode (x i)) n) := by
    obtain ⟨v,e,n,hn,cmp⟩ := h i hi
    rw [law_of_values e] at cmp
    exact ⟨n,hn,(majorizes_copies _ _ n).mp cmp⟩
  have ev := mixture_eventual (encode y) θ (fun i => encode (x i)) powers
  rw [mix_encode] at ev
  have major := ev.mono (fun n hn => (majorizes_copies _ _ n).mpr hn)
  exact ⟨⟨_,rfl,exists_of_eventual major 1⟩,major⟩

theorem power_convex : ConvexityStatement := by
  intro d _ y u hu v hv a b ha hb hab
  obtain ⟨p,rfl,hp⟩ := hu
  obtain ⟨q,rfl,hq⟩ := hv
  let θ : Law Bool := {
    val := fun i => if i then a else b
    nonneg := by intro i; cases i <;> simp [ha,hb]
    total := by simp [hab] }
  let x : Bool → ProbVec d := fun i => if i then p else q
  have mem : ∀ i, 0 < θ i → (x i).val ∈ PowerMajorizationSet d y := by
    intro i _
    cases i
    · exact ⟨q,rfl,hq⟩
    exact ⟨p,rfl,hp⟩
  have e : (mixVector θ x).val = a • p.val + b • q.val := by
    funext j
    simp [mixVector,θ,x]
  rw [← e]
  exact (finite_power_convex θ x y mem).1

end PowerMajorization
