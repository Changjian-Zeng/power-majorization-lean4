import PowerMajorization.Results

noncomputable section
namespace PowerMajorization
open Real Filter

variable {μ ν : Atoms} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The origin of the threshold coordinate is the common minimum m. -/
def shiftedGap (μ ν : Atoms) (m z : ℝ) :=
  exp (-m) * (put μ (m+z) - put ν (m+z))

def Endpoint (μ ν : Atoms) : Prop :=
  moment μ 0 = moment ν 0 → ∀ m : ℝ, Bottom μ m → Bottom ν m → μ.coeff m = ν.coeff m →
    ∀ b : ℝ, (∀ u ∈ μ.coeff.support ∪ ν.coeff.support, u ≤ b) →
      ∀ z ∈ Set.Icc (0:ℝ) (b-m), shiftedGap μ ν m z < 0 →
        ∃ s ∈ shortSteps μ ν m b, 0 < shiftedGap μ ν m (z-s)

theorem shifted_deficit (μ ν : Atoms) (m z : ℝ) :
    shiftedGap μ ν m z < 0 ↔ put μ (m+z) < put ν (m+z) := by
  rw [shiftedGap,← neg_pos,← mul_neg,mul_pos_iff_of_pos_left (exp_pos _),neg_pos,sub_neg]

theorem shifted_gain (μ ν : Atoms) (m z s : ℝ) :
    0 < shiftedGap μ ν m (z-s) ↔ put ν (m+z-s) < put μ (m+z-s) := by
  rw [shiftedGap,mul_pos_iff_of_pos_left (exp_pos _),sub_pos,← add_sub_assoc]

theorem endpoint_iff (hμ : Positive μ) (hν : Positive ν)
    (h1 : moment μ 1 ≤ moment ν 1) : LeftTest μ ν ↔ Endpoint μ ν := by
  constructor
  · intro H eq m bm bn tie b _ z hz neg
    obtain ⟨s,hs,hg,g⟩ := H eq m bm bn tie (m+z) ((shifted_deficit _ _ _ _).mp neg)
    have lt : m < m+z-s := by
      by_contra! h
      rw [put_low bm h,put_low bn h] at g
      exact lt_irrefl _ g
    exact ⟨s,(Set.Finite.mem_toFinset (steps_finite μ ν m (b-m))).mpr
      ⟨hs,hg,by linarith [hz.2]⟩,(shifted_gain _ _ _ _ _).mpr g⟩
  intro H eq m bm bn tie
  obtain ⟨b,hb⟩ := (μ.coeff.support ∪ ν.coeff.support).finite_toSet.exists_le
  obtain ⟨T,bounds,iffT,_⟩ := finite_test hμ hν bm bn tie eq h1 hb
  suffices test : LeftTest μ ν from test eq m bm bn tie
  apply iffT.mpr
  intro t ht neg
  have p := bounds t ht
  have bad := (shifted_deficit μ ν m (t-m)).mpr (by simpa using neg)
  obtain ⟨s,hs,g⟩ := H eq m bm bn tie b hb (t-m) ⟨sub_nonneg.mpr p.1,sub_le_sub_right p.2 _⟩ bad
  exact ⟨s,hs,by simpa using (shifted_gain μ ν m (t-m) s).mp g⟩

theorem discrete_criterion (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ) :
    Criterion Y X ↔ law Y = 0 ∨ law Y = law X ∨
      (StrictTable (law Y) (law X) ∧ Endpoint (law Y) (law X) ∧
        Endpoint (law (flip Y)) (law (flip X))) := by
  refine or_congr_right <| or_congr_right <| and_congr_right fun h => ?_
  exact and_congr (endpoint_iff (law_pos _) (law_pos _) h.2.2.1)
    (endpoint_iff (law_pos _) (law_pos _) (flip_table h).2.2.1)

theorem fixed_dimension_test {d : ℕ} [NeZero d] (x y : ProbVec d) :
    x.val ∈ PowerMajorizationSet d y ↔
    (∃ σ : Equiv.Perm (Fin d), ∀ i, x i = y (σ i)) ∨
    (supportCount y ≤ supportCount x ∧
    (∀ s : ℝ, 0 < s → s < 1 → powerSum y s < powerSum x s) ∧
    (∀ s : ℝ, 1 < s → powerSum x s < powerSum y s) ∧ entropy y < entropy x ∧
    (supportCount y = supportCount x → logSum y < logSum x ∧
      ∀ s : ℝ, s < 0 → powerSum x s < powerSum y s) ∧
    Endpoint (law (encode y)) (law (encode x)) ∧
    Endpoint (law (flip (encode y))) (law (flip (encode x)))) := by
  rw [(power_membership x y).1,VectorTest]
  have low := endpoint_iff (law_pos (encode y)) (law_pos (encode x))
    (by rw [encode_one,encode_one])
  rw [low]
  refine or_congr_right <| and_congr_right fun h => ?_
  have high := endpoint_iff (law_pos (flip (encode y))) (law_pos (flip (encode x)))
    (by
      rw [moment_flip,moment_flip,sub_self,encode_zero,encode_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity))
  rw [high]

end PowerMajorization