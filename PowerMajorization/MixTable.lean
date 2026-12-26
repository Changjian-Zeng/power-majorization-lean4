import PowerMajorization.MixWeights

noncomputable section
namespace PowerMajorization
open Filter Finset Real

variable {α : Type} [Fintype α] {θ : Law α} {μ : Atoms} {ν : α → Atoms}

theorem mix_zero (h : ∀ i, 0 < θ i → μ = ν i ∨ StrictTable μ (ν i)) :
    moment μ 0 ≤ moment (mixLaw θ ν) 0 ∧
      (moment μ 0 = moment (mixLaw θ ν) 0 →
        ∀ i, 0 < θ i → moment μ 0 = moment (ν i) 0) := by
  rw [mix_moment]
  apply mix_lower
  intro i hi
  rcases h i hi with e|s
  · rw [e]
  exact s.1.1

theorem mix_one (h : ∀ i, 0 < θ i → μ = ν i ∨ StrictTable μ (ν i)) :
    moment μ 1 ≤ moment (mixLaw θ ν) 1 ∧
      (moment μ 1 = moment (mixLaw θ ν) 1 →
        ∀ i, 0 < θ i → moment μ 1 = moment (ν i) 1) := by
  rw [mix_moment]
  apply mix_lower
  intro i hi
  rcases h i hi with e|s
  · rw [e]
  exact s.2.2.1

theorem mix_strict (h : ∀ i, 0 < θ i → μ = ν i ∨ StrictTable μ (ν i))
    {j : α} (hj : 0 < θ j) (sj : StrictTable μ (ν j)) :
    StrictTable μ (mixLaw θ ν) := by
  refine ⟨⟨(mix_zero h).1,?_⟩,?_,(mix_one h).1,?_⟩
  · intro eq
    have all := (mix_zero h).2 eq
    have strict := sj.1.2 (all j hj)
    refine ⟨?_,?_⟩
    · rw [mix_slope]
      refine lt_mix ?_ hj strict.1
      intro i hi
      rcases h i hi with e|s
      · rw [e]
      exact (s.1.2 (all i hi)).1.le
    intro r hr
    rw [mix_moment]
    refine mix_lt ?_ hj (strict.2 r hr)
    intro i hi
    rcases h i hi with e|s
    · rw [e]
    exact ((s.1.2 (all i hi)).2 r hr).le
  · intro r hr h1
    rw [mix_moment]
    refine lt_mix ?_ hj (sj.2.1 r hr h1)
    intro i hi
    rcases h i hi with e|s
    · rw [e]
    exact (s.2.1 r hr h1).le
  intro eq
  have all := (mix_one h).2 eq
  have strict := sj.2.2.2 (all j hj)
  refine ⟨?_,?_⟩
  · rw [mix_slope]
    refine mix_lt ?_ hj strict.1
    intro i hi
    rcases h i hi with e|s
    · rw [e]
    exact (s.2.2.2 (all i hi)).1.le
  intro r hr
  rw [mix_moment]
  refine mix_lt ?_ hj (strict.2 r hr)
  intro i hi
  rcases h i hi with e|s
  · rw [e]
  exact ((s.2.2.2 (all i hi)).2 r hr).le

theorem mix_bottom (h : ∀ i, 0 < θ i → μ = ν i ∨ StrictTable μ (ν i))
    (hv : ∀ i, Positive (ν i)) {m : ℝ} (bμ : Bottom μ m) (bν : Bottom (mixLaw θ ν) m)
    (eq : μ.coeff m = (mixLaw θ ν).coeff m) (h0 : moment μ 0 = moment (mixLaw θ ν) 0) :
    ∀ i, 0 < θ i → Bottom (ν i) m ∧ μ.coeff m = (ν i).coeff m := by
  have lower (i : α) (hi : 0 < θ i) (x : ℝ) (hx : x ∈ (ν i).coeff.support) : m ≤ x :=
    bν.2 _ (mix_mem hv hi hx)
  have le (i : α) (hi : 0 < θ i) : (ν i).coeff m ≤ μ.coeff m := by
    rcases h i hi with e|s
    · rw [e]
    apply le_of_tendsto_of_tendsto (moment_limit (lower i hi)) (moment_limit bμ.2)
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_le_mul_of_nonneg_right
      (((s.1.2 ((mix_zero h).2 h0 i hi)).2 _ (neg_neg_of_pos hr)).le) (exp_pos _).le
  rw [mix_coeff] at eq
  intro i hi
  have e := (mix_upper (f := fun j => (ν j).coeff m) le).2 eq.symm i hi
  exact ⟨⟨e.symm ▸ bμ.1,lower i hi⟩,e.symm⟩

end PowerMajorization
