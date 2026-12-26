import PowerMajorization.MixSteps

noncomputable section
namespace PowerMajorization
open Filter Finset Real

theorem tagged_criterion {α ι : Type} [Fintype α] [Fintype ι] {β : α → Type}
    [∀ i, Fintype (β i)] (Y : BinaryClassicalExp ι) (θ : Law α)
    (X : ∀ i, BinaryClassicalExp (β i))
    (h : ∀ i, 0 < θ i → Criterion Y (X i)) : Criterion Y (tagged θ X) := by
  by_cases y0 : law Y = 0
  · exact Or.inl y0
  have cases (i : α) (hi : 0 < θ i) : law Y = law (X i) ∨
      StrictTable (law Y) (law (X i)) ∧ LeftTest (law Y) (law (X i)) ∧
        LeftTest (law (flip Y)) (law (flip (X i))) := (h i hi).resolve_left y0
  right
  rw [flip_tagged,law_tagged,law_tagged]
  by_cases eq : ∀ i, 0 < θ i → law Y = law (X i)
  · exact Or.inl (mix_equal eq)
  push Not at eq
  obtain ⟨j,hj,ne⟩ := eq
  have strict := ((cases j hj).resolve_left ne).1
  refine Or.inr ⟨mix_strict (ν := fun i => law (X i)) ?_ hj strict,
    mix_left (θ := θ) (ν := fun i => law (X i)) (fun i => law_pos _) ?_,
    mix_left (θ := θ) (ν := fun i => law (flip (X i))) (fun i => law_pos _) ?_⟩
  · exact fun i hi => (cases i hi).imp_right And.left
  · exact fun i hi => (cases i hi).imp_right (fun z => ⟨z.1,z.2.1⟩)
  intro i hi
  rcases cases i hi with e|⟨s,_,l⟩
  · left
    exact moment_injective (fun r => by rw [moment_flip,moment_flip,e])
  exact Or.inr ⟨flip_table s,l⟩

end PowerMajorization
