import PowerMajorization.EdgePath

noncomputable section
namespace PowerMajorization
open Filter Finset Real

theorem edgeWeight_ratio (p : ℝ) {n k : ℕ} (hk : k+2 ≤ n) :
    edgeWeight p n (k+1) * (p * ((k:ℝ)+2)) =
      edgeWeight p n k * ((n:ℝ)-(k+1)) := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n (k+1))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : k+1 ≤ n),Nat.cast_add,
    Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1=k+2 by ring] at eq
  unfold edgeWeight
  rw [show n-(k+1)=n-(k+1+1)+1 by omega,pow_succ]
  calc
    _ = ((n.choose (k+1+1) : ℝ) * (k+2)) * (p ^ (n-(k+1+1)) * p) := by ring
    _ = _ := by rw [eq]; ring

theorem edgeWeight_growth {p δ C : ℝ} (hp : 0 < p) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k*δ < n*η →
      C * edgeWeight p n k ≤ edgeWeight p n (k+1) := by
  let L := C*p + 1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨δ / (2*L),by positivity,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (4*L)
  filter_upwards [eventually_ge_atTop N] with n hn k hk
  have large : 4*L < n := hN.trans_le (Nat.cast_le.mpr hn)
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity : 0 < 2*L),mul_right_comm] at hk
  have small : (k:ℝ) * (2*L) < n := (mul_lt_mul_iff_left₀ hd).mp hk
  have eq : L*((k:ℝ)+2) < n := by linarith
  have le : C*p*((k:ℝ)+2) + (k+2) < n := by unfold L at eq; linarith
  have kne : (k:ℝ) + 2 ≤ n := by
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ C*p*((k:ℝ)+2))).trans le.le
  have kN : k+2 ≤ n := by exact_mod_cast kne
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < p*((k:ℝ)+2))).mp
  rw [edgeWeight_ratio p kN,mul_comm C,mul_assoc,← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (by linarith) (edgeWeight_nonneg hp.le n k)

theorem edgeSum_successor (A B : EdgeOperator) (p : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (t : ℝ) (hf : 0 ≤ f t) (hp : 0 ≤ p) :
    ∑ k ∈ range n, edgeWeight p n (k+1) * edgeSlice A B (k+1) f t ≤ edgeSum A B p n f t := by
  rw [edgeSum_apply]
  let v := fun k : ℕ => edgeWeight p n k * edgeSlice A B k f t
  have hn : v n = 0 := by simp [v,edgeWeight]
  have h0 : 0 ≤ v 0 := by
    unfold v
    rw [edgeSlice_zero,one_apply_eq_self]
    exact mul_nonneg (edgeWeight_nonneg hp _ _) hf
  change ∑ k ∈ range n, v (k+1) ≤ ∑ k ∈ range n, v k
  calc
    _ ≤ ∑ k ∈ range (n+1), v k := by rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right h0
    _ = _ := by rw [Finset.sum_range_succ,hn,add_zero]

end PowerMajorization
