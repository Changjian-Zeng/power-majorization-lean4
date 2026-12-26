import PowerMajorization.AtomLaws
noncomputable section
namespace PowerMajorization
open Real
variable {μ ν : Atoms} {m : ℝ}

theorem put_low (h : Bottom μ m) {t : ℝ} (ht : t ≤ m) : put μ t = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  dsimp only
  rw [max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr (ht.trans (h.2 i hi)))),mul_zero]

theorem put_high {b t : ℝ} (h : ∀ i ∈ μ.coeff.support, i ≤ b) (ht : b ≤ t) :
    put μ t = exp t * moment μ 0 - moment μ 1 := by
  rw [put_overlap]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [min_eq_right (exp_le_exp.mpr ((h i hi).trans ht)),one_mul]

theorem steps_finite (μ ν : Atoms) (m D : ℝ) :
    {s : ℝ | 0 < s ∧ s ∈ Steps μ ν m ∧ s ≤ D}.Finite := by
  classical
  let T := ((μ.coeff.support ∪ ν.coeff.support).image (fun u => u-m)).filter (fun s => 0 < s)
  have gen : Steps μ ν m = AddSubmonoid.closure (T : Set ℝ) := by
    unfold Steps
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,T,Finset.mem_coe,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨⟨m+x,h,by ring⟩,hx⟩
    rintro ⟨⟨u,hu,rfl⟩,hx⟩
    exact ⟨hx,by simpa using hu⟩
  choose n hn using fun x : T => exists_nat_gt (D / x.val)
  let F (w : ∀ x : T, Fin (n x)) := ∑ x : T, ((w x).val:ℝ) * x.val
  refine (Set.finite_range F).subset ?_
  rintro s ⟨_,hs,le⟩
  rw [gen,AddSubmonoid.mem_closure_finset] at hs
  obtain ⟨g,_,rfl⟩ := hs
  have bd (x : T) : g x.val < n x := by
    have pos := (Finset.mem_filter.mp x.property).2
    have b := Finset.single_le_sum (f := fun i => g i • i)
      (fun i hi => nsmul_nonneg (Finset.mem_filter.mp hi).2.le _) x.property
    have hlt := (div_lt_iff₀ pos).mp (hn x)
    rw [nsmul_eq_mul] at b
    exact_mod_cast (lt_of_mul_lt_mul_right ((b.trans le).trans_lt hlt) pos.le)
  refine ⟨fun x => ⟨_,bd x⟩,?_⟩
  simpa [F,nsmul_eq_mul] using T.sum_attach (fun i => g i • i)

def pieceValue (c : ℝ × ℝ) (t : ℝ) := c.1 * exp t + c.2

def Pieces (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ S : Finset (ℝ × ℝ), ∀ t, ∃ c ∈ S, f t = pieceValue c t

variable {f g : ℝ → ℝ}

theorem piece_linear (a b : ℝ) : Pieces (fun t => a * exp t + b) :=
  ⟨by fun_prop,{(a,b)},fun _ => ⟨_,Finset.mem_singleton_self _,rfl⟩⟩

theorem piece_zero : Pieces (fun _ => 0) := by simpa using piece_linear 0 0

theorem Pieces.sub (hf : Pieces f) (hg : Pieces g) : Pieces (fun t => f t - g t) := by
  obtain ⟨cf,S,hS⟩ := hf
  obtain ⟨cg,T,hT⟩ := hg
  refine ⟨cf.sub cg,(S ×ˢ T).image (fun p => p.1 - p.2),fun t => ?_⟩
  obtain ⟨a,ha,e⟩ := hS t
  obtain ⟨b,hb,d⟩ := hT t
  refine ⟨a-b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
  simp only [e,d,pieceValue,Prod.fst_sub,Prod.snd_sub]
  ring

theorem Pieces.max (hf : Pieces f) (hg : Pieces g) : Pieces (fun t => max (f t) (g t)) := by
  obtain ⟨cf,S,hS⟩ := hf
  obtain ⟨cg,T,hT⟩ := hg
  refine ⟨cf.max cg,S ∪ T,fun t => ?_⟩
  rcases le_total (g t) (f t) with h|h
  · obtain ⟨a,ha,e⟩ := hS t
    exact ⟨a,Finset.mem_union_left _ ha,(max_eq_left h).trans e⟩
  obtain ⟨a,ha,e⟩ := hT t
  exact ⟨a,Finset.mem_union_right _ ha,(max_eq_right h).trans e⟩

theorem piece_sum (S : Finset ℝ) (f : ℝ → ℝ → ℝ) (h : ∀ i, Pieces (f i)) :
    Pieces (fun t => ∑ i ∈ S, f i t) := by
  induction S using Finset.induction_on with
  | empty => simpa using piece_zero
  | @insert i S hi ih =>
    simpa [Finset.sum_insert hi] using (h i).sub (piece_zero.sub ih)

theorem piece_put (h : Positive μ) (s : ℝ) : Pieces (fun t => put μ (t-s)) := by
  unfold put avg
  apply piece_sum
  intro i
  have eq : (fun t => μ.coeff i * max (exp (t-s) - exp i) 0) =
      (fun t => max (μ.coeff i * exp (-s) * exp t + -(μ.coeff i * exp i)) 0) := by
    funext t
    rw [mul_max_of_nonneg _ _ (h i),mul_zero,sub_eq_add_neg t,exp_add]
    congr 1
    ring
  rw [eq]
  exact (piece_linear _ _).max piece_zero

def sampleSet (a b : ℝ) (f g : ℝ → ℝ) (p q : ℝ × ℝ) :=
  Set.Icc a b ∩ {t | f t = pieceValue p t ∧ g t = pieceValue q t}

theorem piece_samples (hf : Pieces f) (hg : Pieces g) (a b : ℝ) :
    ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc a b) ∧
      ∀ C : ℝ, (∀ t ∈ T, f t ≤ C*g t) → ∀ t ∈ Set.Icc a b, f t ≤ C*g t := by
  classical
  obtain ⟨cf,S,hS⟩ := hf
  obtain ⟨cg,R,hR⟩ := hg
  have pairs (w : (ℝ × ℝ) × (ℝ × ℝ)) :
      ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc a b) ∧ ∀ C : ℝ, (∀ t ∈ T, f t ≤ C*g t) →
        ∀ t ∈ sampleSet a b f g w.1 w.2, f t ≤ C*g t := by
    let K := sampleSet a b f g w.1 w.2
    by_cases hK : K.Nonempty
    · have cont (p : ℝ × ℝ) : Continuous (pieceValue p) := by unfold pieceValue; fun_prop
      have comp : IsCompact K := isCompact_Icc.inter_right
        ((isClosed_eq cf (cont _)).inter (isClosed_eq cg (cont _)))
      obtain ⟨u,hu,lo⟩ := comp.exists_isMinOn hK continuousOn_id
      obtain ⟨v,hv,hi⟩ := comp.exists_isMaxOn hK continuousOn_id
      refine ⟨{u,v},?_,fun C bd t ht => ?_⟩
      · intro t h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl
        · exact hu.1
        exact hv.1
      have left := bd u (by simp)
      have right := bd v (by simp)
      rw [hu.2.1,hu.2.2] at left
      rw [hv.2.1,hv.2.2] at right
      rw [ht.2.1,ht.2.2]
      unfold pieceValue at *
      rcases le_total w.1.1 (C*w.2.1) with h|h
      · have eu := exp_le_exp.mpr (show u ≤ t from lo ht)
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr eu)]
      have ev := exp_le_exp.mpr (show t ≤ v from hi ht)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ev)]
    exact ⟨∅,by simp,fun _ _ t ht => (hK ⟨t,ht⟩).elim⟩
  choose T hT using pairs
  refine ⟨(S ×ˢ R).biUnion T,?_,fun C h t ht => ?_⟩
  · intro t h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact (hT i).1 _ hi
  obtain ⟨p,hp,ep⟩ := hS t
  obtain ⟨q,hq,eq⟩ := hR t
  exact (hT (p,q)).2 C
    (fun i hi => h i (Finset.mem_biUnion.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,hi⟩))
    t ⟨ht,ep,eq⟩


theorem ratio_bound {T : Finset ℝ} (g0 : ∀ t, 0 ≤ g t)
    (pos : ∀ t ∈ T, 0 < f t → 0 < g t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ T, f t ≤ C*g t := by
  obtain ⟨c,h⟩ := (T.finite_toSet.image (fun t => f t / g t)).exists_le
  refine ⟨max 0 c,le_max_left _ _,fun t ht => ?_⟩
  rcases le_or_gt (f t) 0 with hg|hg
  · exact hg.trans (mul_nonneg (le_max_left _ _) (g0 t))
  exact (div_le_iff₀ (pos t ht hg)).mp
    ((h _ ⟨t,ht,rfl⟩).trans (le_max_right _ _))

def shortSteps (μ ν : Atoms) (m b : ℝ) :=
  (steps_finite μ ν m (b-m)).toFinset

def deficit (μ ν : Atoms) (t : ℝ) := max (put ν t - put μ t) 0
def response (μ ν : Atoms) (S : Finset ℝ) (t : ℝ) :=
  ∑ s ∈ S, deficit ν μ (t-s)

theorem response_pos {S : Finset ℝ} {t : ℝ} :
    0 < response μ ν S t ↔ ∃ s ∈ S, put ν (t-s) < put μ (t-s) := by
  unfold response
  constructor
  · intro h
    by_contra! hh
    refine h.not_ge (Finset.sum_nonpos fun i hi => ?_)
    exact max_le (sub_nonpos.mpr (hh i hi)) le_rfl
  rintro ⟨s,hs,h⟩
  exact lt_of_lt_of_le ((sub_pos.mpr h).trans_le (le_max_left _ _))
    (Finset.single_le_sum (f := fun u => deficit ν μ (t-u)) (fun _ _ => le_max_right _ _) hs)

theorem deficit_pos {t : ℝ} : 0 < deficit μ ν t ↔ put μ t < put ν t := by
  simp [deficit]

theorem finite_pieces (hμ : Positive μ) (hν : Positive ν) (m b : ℝ) (S : Finset ℝ) :
    ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc m b) ∧
      ∀ C : ℝ, (∀ t ∈ T, deficit μ ν t ≤ C*response μ ν S t) →
        ∀ t ∈ Set.Icc m b, deficit μ ν t ≤ C*response μ ν S t := by
  apply piece_samples
  · unfold deficit
    simpa using ((piece_put hν 0).sub (piece_put hμ 0)).max piece_zero
  exact piece_sum S _ fun s => ((piece_put hμ s).sub (piece_put hν s)).max piece_zero

theorem finite_test (hμ : Positive μ) (hν : Positive ν) (bμ : Bottom μ m) (bν : Bottom ν m)
    (eq : μ.coeff m = ν.coeff m) (h0 : moment μ 0 = moment ν 0)
    (h1 : moment μ 1 ≤ moment ν 1) {b : ℝ}
    (hb : ∀ u ∈ μ.coeff.support ∪ ν.coeff.support, u ≤ b) :
    ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc m b) ∧
      (LeftTest μ ν ↔ ∀ t ∈ T, put μ t < put ν t →
        ∃ s ∈ shortSteps μ ν m b, put ν (t-s) < put μ (t-s)) ∧
      (LeftTest μ ν → ∃ C : ℝ, 0 ≤ C ∧
        ∀ t, deficit μ ν t ≤ C * response μ ν (shortSteps μ ν m b) t) := by
  let S := shortSteps μ ν m b
  obtain ⟨T,range,extend⟩ := finite_pieces hμ hν m b S
  have mem (s) : s ∈ S ↔ 0 < s ∧ s ∈ Steps μ ν m ∧ s ≤ b-m := Set.Finite.mem_toFinset _
  have fw (test : LeftTest μ ν) : ∀ t ∈ T, put μ t < put ν t →
        ∃ s ∈ S, put ν (t-s) < put μ (t-s) := by
    intro t ht neg
    obtain ⟨s,pos,hs,good⟩ := test h0 m bμ bν eq t neg
    have htm : m < t-s := by
      by_contra! e
      rw [put_low bμ e,put_low bν e] at good
      exact (lt_irrefl _) good
    exact ⟨s,(mem s).mpr ⟨pos,hs,by linarith [(range t ht).2]⟩,good⟩
  have bound (ok : ∀ t ∈ T, put μ t < put ν t → ∃ s ∈ S, put ν (t-s) < put μ (t-s)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, deficit μ ν t ≤ C * response μ ν S t := by
    have hn (t) : 0 ≤ response μ ν S t := Finset.sum_nonneg fun _ _ => le_max_right _ _
    obtain ⟨C,hc,localBd⟩ := ratio_bound (f := deficit μ ν) (T := T) hn
      (fun t ht h => response_pos.mpr (ok t ht (deficit_pos.mp h)))
    refine ⟨C,hc,fun t => ?_⟩
    by_cases h : t ∈ Set.Icc m b
    · exact extend C localBd t h
    refine le_trans (max_le (sub_nonpos.mpr ?_) le_rfl) (mul_nonneg hc (hn _))
    simp only [Set.mem_Icc,not_and_or,not_le] at h
    rcases h with h|h
    · rw [put_low bν h.le,put_low bμ h.le]
    rw [put_high (μ := ν) (fun i hi => hb i (Finset.mem_union_right _ hi)) h.le,
      put_high (μ := μ) (fun i hi => hb i (Finset.mem_union_left _ hi)) h.le,h0]
    exact sub_le_sub_left h1 _
  refine ⟨T,range,⟨fw,fun ok => ?_⟩,fun test => bound (fw test)⟩
  obtain ⟨C,hc,H⟩ := bound ok
  intro _ r hr _ _ t ht
  have e : r = m := le_antisymm (hr.2 _ (Finsupp.mem_support_iff.mpr bμ.1.ne'))
    (bμ.2 _ (Finsupp.mem_support_iff.mpr hr.1.ne'))
  subst r
  have ht' := (deficit_pos.mpr ht).trans_le (H t)
  obtain ⟨s,hs,g⟩ := response_pos.mp (pos_of_mul_pos_right ht' hc)
  exact ⟨s,((mem s).mp hs).1,((mem s).mp hs).2.1,g⟩

theorem finite_repair (hμ : Positive μ) (hν : Positive ν) (bμ : Bottom μ m) (bν : Bottom ν m)
    (eq : μ.coeff m = ν.coeff m) (h0 : moment μ 0 = moment ν 0)
    (h1 : moment μ 1 ≤ moment ν 1) (test : LeftTest μ ν) :
    ∃ S : Finset ℝ, (∀ s ∈ S, 0 < s ∧ s ∈ Steps μ ν m) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
        max (put ν t - put μ t) 0 ≤ C * ∑ s ∈ S, max (put μ (t-s) - put ν (t-s)) 0 := by
  obtain ⟨b,hb⟩ := (μ.coeff.support ∪ ν.coeff.support).finite_toSet.exists_le
  obtain ⟨_,_,_,bd⟩ := finite_test hμ hν bμ bν eq h0 h1 hb
  refine ⟨shortSteps μ ν m b,fun s hs => ?_,bd test⟩
  have H := (Set.Finite.mem_toFinset (steps_finite μ ν m (b-m))).mp hs
  exact ⟨H.1,H.2.1⟩

end PowerMajorization