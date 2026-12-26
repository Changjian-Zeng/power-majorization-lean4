import PowerMajorization.MixMain
import PowerMajorization.BinaryOrder

noncomputable section
namespace PowerMajorization
open Filter Finset

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ]

theorem tagged_eventual {β : α → Type} [∀ i, Fintype (β i)]
    (Y : BinaryClassicalExp ι) (θ : Law α) (X : ∀ i, BinaryClassicalExp (β i))
    (h : ∀ i, 0 < θ i → ∃ n : ℕ, 1 ≤ n ∧ Converts (copies Y n) (copies (X i) n)) :
    ∀ᶠ n : ℕ in atTop, Converts (copies Y n) (copies (tagged θ X) n) :=
  (binary_order Y _).2.mpr (tagged_criterion Y θ X
    (fun i hi => (binary_order Y (X i)).1.mp (h i hi)))

def mixVector (θ : Law α) (x : α → Law κ) : Law κ where
  val j := ∑ i, θ i * x i j
  nonneg j := Finset.sum_nonneg fun i _ => mul_nonneg (θ.nonneg i) ((x i).nonneg j)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,(x _).total,mul_one]
    exact θ.total

def mixExperiment (θ : Law α) (X : α → BinaryClassicalExp κ) : BinaryClassicalExp κ :=
  ⟨mixVector θ (fun i => (X i).p),mixVector θ (fun i => (X i).q)⟩

def copyChannel (K : Channel ι κ) (n : ℕ) : Channel (Fin n → ι) (Fin n → κ) where
  entry x y := ∏ j, K.entry (x j) (y j)
  nonneg x y := Finset.prod_nonneg fun j _ => K.nonneg _ _
  rows x := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => κ) (fun j y => K.entry (x j) y)]
    simp [K.rows]

theorem Sends.copies {K : Channel ι κ} {p : Law ι} {q : Law κ}
    (h : Sends K p q) (n : ℕ) : Sends (copyChannel K n) (tensorPow p n) (tensorPow q n) := by
  intro y
  simp only [tensorPow,copyChannel,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun j x => p x * K.entry x (y j))]
  exact Finset.prod_congr rfl fun j _ => h (y j)

def eraseTag (α κ : Type) [Fintype κ] [DecidableEq κ] :
    Channel (Σ _ : α, κ) κ where
  entry z j := if z.2 = j then 1 else 0
  nonneg _ _ := by split <;> norm_num
  rows z := by simp

theorem eraseTag_sends [DecidableEq κ] (θ : Law α) (x : α → Law κ) :
    Sends (eraseTag α κ) (tagLaw (β := fun _ => κ) θ x) (mixVector θ x) := by
  intro j
  rw [Fintype.sum_sigma]
  simp [tagLaw,mixVector,eraseTag]

theorem forget_tags (θ : Law α) (X : α → BinaryClassicalExp κ) (n : ℕ) :
    Converts (copies (tagged (β := fun _ => κ) θ X) n) (copies (mixExperiment θ X) n) := by
  classical
  exact ⟨copyChannel (eraseTag α κ) n,(eraseTag_sends θ (fun i => (X i).p)).copies n,
    (eraseTag_sends θ (fun i => (X i).q)).copies n⟩

theorem mixture_eventual (Y : BinaryClassicalExp ι) (θ : Law α) (X : α → BinaryClassicalExp κ)
    (h : ∀ i, 0 < θ i → ∃ n : ℕ, 1 ≤ n ∧ Converts (copies Y n) (copies (X i) n)) :
    ∀ᶠ n : ℕ in atTop, Converts (copies Y n) (copies (mixExperiment θ X) n) := by
  filter_upwards [tagged_eventual (β := fun _ => κ) Y θ X h] with n hn
  exact blackwell_sufficient _ _ fun t =>
    (overlap_mono hn t).trans (overlap_mono (forget_tags θ X n) t)

end PowerMajorization
