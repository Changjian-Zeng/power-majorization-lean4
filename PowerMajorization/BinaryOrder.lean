import PowerMajorization.OrderStrict
import PowerMajorization.Extreme
import PowerMajorization.TiltPut

noncomputable section
namespace PowerMajorization
open Real Filter Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] {μ ν : Atoms} {n : ℕ}
    {Y : BinaryClassicalExp ι} {X : BinaryClassicalExp κ}

theorem power_lorenz (Y : BinaryClassicalExp ι) (X : BinaryClassicalExp κ) (n : ℕ) :
    Converts (copies Y n) (copies X n) ↔ ∀ t : ℝ, overlap (law Y ^ n) t ≤ overlap (law X ^ n) t := by
  rw [blackwell,law_copies,law_copies]

theorem equal_of_power (hμ : Positive μ) (hν : Positive ν) (hn : 1 ≤ n)
    (e : μ^n = ν^n) : μ = ν := by
  apply moment_injective
  intro s
  rw [← pow_left_inj₀ (moment_nonneg hμ s) (moment_nonneg hν s) (Nat.ne_of_gt hn),
    ← moment_pow,← moment_pow,e]

theorem strict_of_power (hμ : Positive μ) (hν : Positive ν) (hn : 1 ≤ n)
    (e : StrictTable (μ^n) (ν^n)) : StrictTable μ ν := by
  simp only [StrictTable,LowerTable,moment_pow,slope_pow] at e
  have lt (s) := (pow_lt_pow_iff_left₀ (moment_nonneg hν s) (moment_nonneg hμ s)
    (Nat.ne_of_gt hn)).mp
  refine ⟨⟨(pow_le_pow_iff_left₀ (moment_nonneg hμ _) (moment_nonneg hν _) (Nat.ne_of_gt hn)).mp
    e.1.1,fun eq => ?_⟩,fun s hs ht =>
      lt_of_pow_lt_pow_left₀ n (moment_nonneg hν _) (e.2.1 s hs ht),
    (pow_le_pow_iff_left₀ (moment_nonneg hμ _) (moment_nonneg hν _) (Nat.ne_of_gt hn)).mp
      e.2.2.1,fun eq => ?_⟩
  · obtain ⟨d,r⟩ := e.1.2 (congrArg (fun x : ℝ => x^n) eq)
    rw [eq] at d
    exact ⟨lt_of_mul_lt_mul_left d (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (moment_nonneg hν _) _)),fun s hs => lt s (r s hs)⟩
  obtain ⟨d,r⟩ := e.2.2.2 (congrArg (fun x : ℝ => x^n) eq)
  rw [eq] at d
  exact ⟨lt_of_mul_lt_mul_left d (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (moment_nonneg hν _) _)),fun s hs => lt s (r s hs)⟩

theorem power_test (hn : 1 ≤ n) (h : Converts (copies Y n) (copies X n)) :
    LeftTest (law Y) (law X) := by
  intro eq
  refine left_test_of_power (law_pos Y) (law_pos X) hn (fun t => ?_) eq
  rw [put_overlap,put_overlap,moment_pow,moment_pow,eq]
  exact sub_le_sub_left ((power_lorenz Y X n).mp h t) _

theorem criterion_of_power (hn : 1 ≤ n) (h : Converts (copies Y n) (copies X n)) :
    Criterion Y X := by
  by_cases eq : law Y = law X
  · exact Or.inr (Or.inl eq)
  have ne : law (copies Y n) ≠ law (copies X n) := by
    rw [law_copies,law_copies]
    exact fun e => eq (equal_of_power (law_pos _) (law_pos _) hn e)
  have ht := strict_of_comparison h ne
  rw [law_copies,law_copies] at ht
  refine Or.inr (Or.inr ⟨strict_of_power (law_pos _) (law_pos _) hn ht,power_test hn h,
    power_test hn ?_⟩)
  obtain ⟨K,hp,hq⟩ := h
  exact ⟨K,hq,hp⟩

theorem positive_right (hμ : Positive μ) (h : StrictTable μ ν) : ν ≠ 0 := by
  have hs := (moment_nonneg hμ _).trans_lt (h.2.1 (1/2) (by norm_num) (by norm_num))
  intro he
  simp [he,moment] at hs

theorem left_threshold (hμ : Positive μ) (hν : Positive ν) (ne : μ ≠ 0)
    (h : StrictTable μ ν) (test : LeftTest μ ν) :
    ∃ a : ℝ, (moment μ 0 = moment ν 0 → slope μ 0 / moment μ 0 < a) ∧
      ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, z ≤ a → overlap (μ^n) (n*z) ≤ overlap (ν^n) (n*z) := by
  have nz := positive_right hμ h
  rcases h.1.1.eq_or_lt with he|lt
  · obtain ⟨m,bμ⟩ := bottom_exists hμ ne
    obtain ⟨l,bν⟩ := bottom_exists hν nz
    obtain ⟨η,hη,near⟩ := near_edge hμ hν bμ bν he h.2.2.1 (h.1.2 he).2 test
    have gap : slope μ 0 / moment μ 0 < slope ν 0 / moment ν 0 := by
      rw [he]
      exact div_lt_div_of_pos_right (h.1.2 he).1 (moment_pos hν nz 0)
    obtain ⟨a,ha,hb⟩ := exists_between gap
    refine ⟨a,fun _ => ha,?_⟩
    filter_upwards [near,left_put hμ hν ne nz h.1 he bμ hη hb] with n low mid z hz
    have putBd : put (ν^n) (n*z) ≤ put (μ^n) (n*z) := by
      rcases le_total z (m+η) with lt|lt
      · exact low _ (mul_le_mul_of_nonneg_left lt (Nat.cast_nonneg n))
      exact mid z ⟨lt,hz⟩
    rw [put_overlap,put_overlap,moment_pow,moment_pow,he] at putBd
    exact (sub_le_sub_iff_left _).mp putBd
  exact ⟨_,fun eq => (lt.ne eq).elim,left_overlap hμ hν ne nz lt (sub_one_lt _)⟩

theorem flipped_ne_zero (ne : law Y ≠ 0) : law (flip Y) ≠ 0 := by
  have h : 0 < moment (law (flip Y)) 0 := by rw [moment_flip]; exact moment_pos (law_pos _) ne _
  intro hz
  simp [hz,moment] at h

theorem eventual_of_criterion (h : Criterion Y X) :
    ∀ᶠ n : ℕ in atTop, Converts (copies Y n) (copies X n) := by
  by_cases h0 : law Y = 0
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [power_lorenz,h0,zero_pow hn.ne']
    intro t
    rw [overlap,avg_zero]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg ((law_pos X).pow n i) (le_min (exp_pos _).le (exp_pos _).le)
  rcases h.resolve_left h0 with eq|⟨table,lo,hi⟩
  · exact Eventually.of_forall fun n => (power_lorenz _ _ _).mpr (by rw [eq]; exact fun _ => le_rfl)
  obtain ⟨a,ha,low⟩ := left_threshold (law_pos _) (law_pos _) h0 table lo
  obtain ⟨c,hc,high⟩ := left_threshold (law_pos _) (law_pos _) (flipped_ne_zero h0)
    (flip_table table) hi
  have hb : moment (law Y) 1 = moment (law X) 1 → -c < slope (law Y) 1 / moment (law Y) 1 := by
    simp only [moment_flip,slope_flip,sub_zero,neg_div] at hc
    exact fun eq => neg_lt.mp (hc eq)
  have mid := middle_overlap (law_pos Y) (law_pos X) h0 (positive_right (law_pos _) table)
    table ha hb
  filter_upwards [low,high,mid,eventually_gt_atTop 0] with n left right center hn
  rw [power_lorenz]
  intro t
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨z,rfl⟩ : ∃ z : ℝ, t = (n:ℝ)*z := ⟨t/n,(mul_div_cancel₀ t pos.ne').symm⟩
  rcases le_total z a with l|l
  · exact left z l
  rcases le_total z (-c) with r|r
  · exact center z ⟨l,r⟩
  have swap := right (-z) (by linarith)
  rw [mul_neg,overlap_flip_pow,overlap_flip_pow] at swap
  exact le_of_mul_le_mul_left swap (exp_pos _)

theorem exists_of_eventual {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n) (k : ℕ) :
    ∃ n, k ≤ n ∧ P n := ((eventually_ge_atTop k).and h).exists

theorem binary_order : BinaryOrderStatement := by
  intro α β _ _ Y X
  have e : (∃ n : ℕ, 1 ≤ n ∧ Converts (copies Y n) (copies X n)) → Criterion Y X :=
    fun ⟨_,hn,h⟩ => criterion_of_power hn h
  exact ⟨⟨e,fun h => exists_of_eventual (eventual_of_criterion h) 1⟩,
    ⟨fun h => e (exists_of_eventual h 1),eventual_of_criterion⟩⟩

end PowerMajorization