import PowerMajorization.OrderBlackwell

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem uniform_balanced [Nonempty ι] (K : Channel ι ι) :
    Sends K (uniform ι) (uniform ι) ↔ ∀ j, ∑ i, K.entry i j = 1 := by
  have ne : (Fintype.card ι : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [Sends,uniform,← Finset.mul_sum]
  exact forall_congr' fun j => ⟨fun h => mul_left_cancel₀ ne (h.trans (mul_one _).symm),
    fun e => by rw [e,mul_one]⟩

theorem majorizes_uniform [Nonempty ι] (x y : Law ι) :
    Majorizes x y ↔ Converts ⟨uniform ι,y⟩ ⟨uniform ι,x⟩ := by
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨K.toChannel,(uniform_balanced _).mpr K.cols,hK⟩
  · rintro ⟨K,hK,h⟩
    exact ⟨⟨K,(uniform_balanced _).mp hK⟩,h⟩

def excess (x : ι → ℝ) (r : ℝ) := ∑ i, hinge r (x i)

theorem uniform_overlap [Nonempty ι] (x : Law ι) (t : ℝ) :
    overlap (law ⟨uniform ι,x⟩) t = 1 - excess x.val (exp t * (Fintype.card ι : ℝ)⁻¹) := by
  rw [overlap_law,eq_sub_iff_add_eq,excess,← Finset.sum_add_distrib]
  refine Eq.trans ?_ x.total
  apply Finset.sum_congr rfl
  intro i _
  let r := exp t * (Fintype.card ι : ℝ)⁻¹
  change min r (x i) + max (x i-r) 0 = x i
  rcases le_total r (x i) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]

theorem majorizes_excess (x y : Law ι) :
    Majorizes x y ↔ ∀ r : ℝ, 0 ≤ r → excess x.val r ≤ excess y.val r := by
  let _ : Nonempty ι := x.nonempty
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  rw [majorizes_uniform,blackwell]
  simp only [uniform_overlap,sub_le_sub_iff_left]
  constructor
  · intro h r hr
    rcases hr.eq_or_lt with rfl|pos
    · have e (z : Law ι) : excess z.val 0 = 1 := by
        simpa only [excess,hinge,sub_zero,max_eq_left (z.nonneg _)] using z.total
      rw [e x,e y]
    have eq : exp (log (r*(Fintype.card ι : ℝ))) * (Fintype.card ι : ℝ)⁻¹ = r := by
      rw [exp_log (mul_pos pos hn),mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]
    simpa only [eq] using h (log (r*(Fintype.card ι : ℝ)))
  · exact fun h t => h _ (by positivity)

variable {n : ℕ}

def topSum (x : Fin n → ℝ) (k : ℕ) := ∑ i, if i.val < k then x i else 0

theorem topSum_le_excess (x : Fin n → ℝ) (k : ℕ) (r : ℝ) :
    topSum x k - topSum (fun _ : Fin n => r) k ≤ excess x r := by
  rw [topSum,topSum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [hinge]
  split
  · exact le_max_left _ _
  · rw [sub_zero]
    exact le_max_right _ _

theorem topSum_eq_excess {x : Fin n → ℝ} {k : ℕ} {r : ℝ}
    (hi : ∀ i, i.val < k → r ≤ x i) (lo : ∀ i, k ≤ i.val → x i ≤ r) :
    topSum x k - topSum (fun _ : Fin n => r) k = excess x r := by
  rw [topSum,topSum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hinge]
  split
  next h => rw [max_eq_left (sub_nonneg.mpr (hi i h))]
  next h => rw [max_eq_right (sub_nonpos.mpr (lo i (not_lt.mp h))),sub_zero]

theorem topSum_support {x : Fin n → ℝ} (hx : Antitone x) (pos : ∀ i, 0 ≤ x i) (k : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ topSum x k - topSum (fun _ : Fin n => r) k = excess x r := by
  by_cases h : k < n
  · exact ⟨x ⟨k,h⟩,pos _,topSum_eq_excess (fun i hi => hx (Fin.le_def.mpr hi.le))
      (fun i hi => hx (Fin.le_def.mpr hi))⟩
  exact ⟨0,le_rfl,topSum_eq_excess (fun i _ => pos i) (fun i hi => False.elim (by omega))⟩

theorem excess_support {x : Fin n → ℝ} (hx : Antitone x) (r : ℝ) :
    ∃ k : ℕ, topSum x k - topSum (fun _ : Fin n => r) k = excess x r := by
  let S := Finset.univ.filter fun i => x i ≤ r
  by_cases h : S.Nonempty
  · let j := S.min' h
    have hj : x j ≤ r := (Finset.mem_filter.mp (S.min'_mem h)).2
    refine ⟨j.val,topSum_eq_excess ?_ (fun i hi => (hx (Fin.le_def.mpr hi)).trans hj)⟩
    intro i hi
    by_contra! lt
    have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.le⟩
    exact hi.not_ge (Fin.le_def.mp (S.min'_le i mem))
  refine ⟨n,topSum_eq_excess ?_ (fun i hi => False.elim (by omega))⟩
  intro i _
  by_contra! lt
  exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt.le⟩⟩

theorem sorted_law (x : Law ι) :
    ∃ a : Fin (Fintype.card ι) ≃ ι, Antitone (x.val ∘ a) := by
  let e := (Fintype.equivFin ι).symm
  let f := fun i => -(x (e i))
  refine ⟨(Tuple.sort f).trans e,fun i j h => ?_⟩
  exact neg_le_neg_iff.mp (Tuple.monotone_sort f h)

theorem excess_reindex (x : Law ι) (a : Fin n ≃ ι) (r : ℝ) :
    excess (x.val ∘ a) r = excess x.val r :=
  Fintype.sum_equiv a _ _ (fun _ => rfl)

theorem majorizes_iff_descending (x y : Law ι) : Majorizes x y ↔ DescendingSums x y := by
  rw [majorizes_excess]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := sorted_law x
    obtain ⟨b,hb⟩ := sorted_law y
    refine ⟨a,b,ha,hb,fun k => ?_⟩
    obtain ⟨r,hr,e⟩ := topSum_support hb (fun i => y.nonneg (b i)) k
    have le := topSum_le_excess (x.val ∘ a) k r
    rw [excess_reindex] at le e
    exact (sub_le_sub_iff_right _).mp ((le.trans (h r hr)).trans_eq e.symm)
  · rintro ⟨a,b,ha,hb,h⟩ r _
    obtain ⟨k,e⟩ := excess_support ha r
    have le := topSum_le_excess (y.val ∘ b) k r
    rw [excess_reindex] at le e
    exact e.symm.trans_le ((sub_le_sub (h k) le_rfl).trans le)

end PowerMajorization
