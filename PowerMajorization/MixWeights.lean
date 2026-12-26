import PowerMajorization.Labels

noncomputable section
namespace PowerMajorization
open Filter Finset Real AddMonoidAlgebra

variable {α : Type} [Fintype α] {θ : Law α} {μ : Atoms} {ν : α → Atoms}

def mixLaw (θ : Law α) (ν : α → Atoms) : Atoms := ∑ i, θ i • ν i
def mixReal (θ : Law α) (f : α → ℝ) : ℝ := ∑ i, θ i * f i

theorem mix_coeff (θ : Law α) (ν : α → Atoms) (u : ℝ) :
    (mixLaw θ ν).coeff u = mixReal θ (fun i => (ν i).coeff u) := by
  rw [mixLaw,coeff_sum,Finsupp.finsetSum_apply]
  simp [mixReal]

theorem mix_moment (θ : Law α) (ν : α → Atoms) (s : ℝ) :
    moment (mixLaw θ ν) s = mixReal θ (fun i => moment (ν i) s) := by
  simp only [moment,mixLaw,avg_sum,avg_smul,mixReal]

theorem mix_slope (θ : Law α) (ν : α → Atoms) (s : ℝ) :
    slope (mixLaw θ ν) s = mixReal θ (fun i => slope (ν i) s) := by
  simp only [slope,mixLaw,avg_sum,avg_smul,mixReal]

theorem mix_put (θ : Law α) (ν : α → Atoms) (s : ℝ) :
    put (mixLaw θ ν) s = mixReal θ (fun i => put (ν i) s) := by
  simp only [put,mixLaw,avg_sum,avg_smul,mixReal]

theorem mix_mem (hv : ∀ i, Positive (ν i)) {i : α} (hi : 0 < θ i)
    {s : ℝ} (hs : s ∈ (ν i).coeff.support) : s ∈ (mixLaw θ ν).coeff.support := by
  apply Finsupp.mem_support_iff.mpr
  rw [mix_coeff,mixReal]
  exact (Finset.sum_pos' (fun j _ => mul_nonneg (θ.nonneg j) (hv j s))
    ⟨i,Finset.mem_univ _,mul_pos hi ((hv i).pos hs)⟩).ne'

theorem mix_same (θ : Law α) (c : ℝ) : mixReal θ (fun _ => c) = c := by
  rw [mixReal,← Finset.sum_mul,θ.total,one_mul]

variable {f g : α → ℝ} {c : ℝ}

theorem mix_mono (h : ∀ i, 0 < θ i → f i ≤ g i) :
    mixReal θ f ≤ mixReal θ g ∧ (mixReal θ f = mixReal θ g →
      ∀ i, 0 < θ i → f i = g i) := by
  have le (i) (_ : i ∈ (Finset.univ : Finset α)) : θ i * f i ≤ θ i * g i := by
    rcases (θ.nonneg i).eq_or_lt with e|p
    · rw [← e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (h i p) p.le
  refine ⟨Finset.sum_le_sum le,?_⟩
  intro e i hi
  by_contra ne
  exact (Finset.sum_lt_sum le
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (h i hi) ne) hi⟩).ne e

theorem mix_lower (h : ∀ i, 0 < θ i → c ≤ f i) :
    c ≤ mixReal θ f ∧ (c = mixReal θ f → ∀ i, 0 < θ i → c = f i) := by
  simpa only [mix_same] using (mix_mono (f := fun _ => c) h)

theorem mix_upper (h : ∀ i, 0 < θ i → f i ≤ c) :
    mixReal θ f ≤ c ∧ (mixReal θ f = c → ∀ i, 0 < θ i → f i = c) := by
  simpa only [mix_same] using (mix_mono (g := fun _ => c) h)

theorem mix_lt (h : ∀ i, 0 < θ i → f i ≤ c) {j : α} (hj : 0 < θ j)
    (lt : f j < c) : mixReal θ f < c :=
  lt_of_le_of_ne (mix_upper h).1 (fun eq => lt.ne ((mix_upper h).2 eq j hj))

theorem lt_mix (h : ∀ i, 0 < θ i → c ≤ f i) {j : α} (hj : 0 < θ j)
    (lt : c < f j) : c < mixReal θ f :=
  lt_of_le_of_ne (mix_lower h).1 (fun eq => lt.ne ((mix_lower h).2 eq j hj))

theorem mix_equal (h : ∀ i, 0 < θ i → μ = ν i) : μ = mixLaw θ ν := by
  ext u
  rw [mix_coeff]
  refine le_antisymm (mix_lower ?_).1 (mix_upper ?_).1 <;> intro i hi <;> rw [h i hi]

end PowerMajorization
