import FactorCounting.DensityAll

/-!
# Every value has density zero (MathOverflow 376929, question (3)), fully machine-checked

`density_zero`: for every `v` and every `ε > 0`, eventually `occ N v ≤ ε N`.

Route (pigeonhole over disjoint groups of primes, instead of exact inclusion–exclusion):
* `prime_block`: `Σ_p 1/p = ∞` gives, beyond any `m0`, a block of primes `(m0, M]` with `Σ 1/p ≥ B`;
* `prod_le_of_sum`: `∏_{p ∈ G} (1 - 1/p) ≤ 1 / (1 + Σ_{p ∈ G} 1/p)`;
* `card_coprime_le`: `#{x ≤ N : gcd(Q, x) = 1} ≤ ((N+1)/Q + 1) φ(Q)`;
* `totient_prod_primes`: `φ(∏_{p ∈ G} p) = ∏_{p ∈ G} (p - 1)`;
* with `k + 1` disjoint blocks `G_0..G_k`, an `x` with at most `k` divisors in `[2, z]` is coprime to some
  `Q_i = ∏_{G_i} p`; so `#fewSet N z k ≤ Σ_i #{x ≤ N : gcd(Q_i, x) = 1} ≤ (ε/2)(N+1) + Σ Q_i`;
* combined with `occ_le_few'` (DensityAll.lean, which uses the main theorem).
-/

namespace FactorCounting

open Finset Real

/-- Blocks of primes with large reciprocal sum exist beyond any point. -/
theorem prime_block (B : ℝ) (m0 : ℕ) :
    ∃ M, m0 ≤ M ∧ B ≤ ∑ p ∈ (Ioc m0 M).filter Nat.Prime, (1 : ℝ) / p := by
  by_contra hcon
  push Not at hcon
  apply not_summable_one_div_on_primes
  set f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n)
  have hf0 : ∀ n, 0 ≤ f n := by
    intro n; simp only [f, Set.indicator]; split_ifs <;> positivity
  have hf1 : ∀ n, f n ≤ 1 := by
    intro n; simp only [f, Set.indicator]; split_ifs
    · rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h
    · norm_num
  refine summable_of_sum_range_le hf0 (c := (m0 + 1 : ℝ) + max B 0) fun n => ?_
  have hsub : range n ⊆ range (m0 + 1) ∪ Ioc m0 n := by
    intro i hi; simp only [mem_range, mem_union, mem_Ioc] at hi ⊢; omega
  have hdisj : Disjoint (range (m0 + 1)) (Ioc m0 n) := by
    rw [disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ioc] at h1 h2; omega
  calc ∑ i ∈ range n, f i ≤ ∑ i ∈ range (m0 + 1) ∪ Ioc m0 n, f i :=
        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf0 i)
    _ = ∑ i ∈ range (m0 + 1), f i + ∑ i ∈ Ioc m0 n, f i := sum_union hdisj
    _ ≤ (m0 + 1 : ℝ) + max B 0 := by
        gcongr
        · calc ∑ i ∈ range (m0 + 1), f i ≤ ∑ i ∈ range (m0 + 1), (1 : ℝ) := sum_le_sum fun i _ => hf1 i
            _ = m0 + 1 := by simp
        · have heq : ∑ i ∈ Ioc m0 n, f i = ∑ p ∈ (Ioc m0 n).filter Nat.Prime, (1 : ℝ) / p := by
            rw [sum_filter]; apply sum_congr rfl; intro i _
            by_cases h : Nat.Prime i <;> simp [f, Set.indicator, h]
          rw [heq]
          by_cases hn : m0 ≤ n
          · exact (hcon n hn).le.trans (le_max_left _ _)
          · rw [show (Ioc m0 n).filter Nat.Prime = ∅ by
                ext i; simp only [mem_filter, mem_Ioc, Finset.notMem_empty, iff_false]; omega]
            simp

/-- `∏ (1 - 1/p) ≤ 1 / (1 + Σ 1/p)` over a finite set of primes. -/
theorem prod_le_of_sum (G : Finset ℕ) (hG : ∀ p ∈ G, p.Prime) :
    ∏ p ∈ G, (1 - (1 : ℝ) / p) ≤ 1 / (1 + ∑ p ∈ G, (1 : ℝ) / p) := by
  have h1 : ∏ p ∈ G, (1 - (1 : ℝ) / p) ≤ ∏ p ∈ G, exp (-((1 : ℝ) / p)) := by
    apply prod_le_prod
    · intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hG p hp).two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · intro p _; exact one_sub_le_exp_neg _
  rw [← exp_sum, sum_neg_distrib] at h1
  refine h1.trans ?_
  set S := ∑ p ∈ G, (1 : ℝ) / p
  have hS : 0 ≤ S := sum_nonneg fun p _ => by positivity
  rw [exp_neg, le_div_iff₀ (by linarith), inv_mul_eq_div, div_le_one (exp_pos S)]
  linarith [add_one_le_exp S]

/-- Coprime residues in `[0, Q m)` number `m φ(Q)`. -/
lemma card_coprime_Ico (Q m : ℕ) :
    #{x ∈ Ico 0 (Q * m) | Q.Coprime x} = m * Nat.totient Q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Q * (m + 1) = Q * m + Q by ring,
      ← Ico_union_Ico_eq_Ico (Nat.zero_le (Q * m)) (by omega : Q * m ≤ Q * m + Q),
      filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      ih, Nat.filter_coprime_Ico_eq_totient]
    ring

/-- `#{x ≤ N : gcd(Q, x) = 1} ≤ ((N+1)/Q + 1) φ(Q)`. -/
theorem card_coprime_le (Q N : ℕ) (hQ : 1 ≤ Q) :
    #{x ∈ range (N + 1) | Q.Coprime x} ≤ ((N + 1) / Q + 1) * Nat.totient Q := by
  rw [← card_coprime_Ico]
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_range, mem_Ico] at hx ⊢
  refine ⟨⟨Nat.zero_le _, ?_⟩, hx.2⟩
  have := Nat.lt_div_mul_add (a := N + 1) (b := Q) (by omega)
  nlinarith [Nat.div_mul_le_self (N + 1) Q]

/-- `φ(∏_{p ∈ G} p) = ∏_{p ∈ G} (p - 1)` for a finite set of primes. -/
theorem totient_prod_primes (G : Finset ℕ) (hG : ∀ p ∈ G, p.Prime) :
    Nat.totient (∏ p ∈ G, p) = ∏ p ∈ G, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors (∏ p ∈ G, p)
  rw [Nat.primeFactors_prod hG] at h
  have hpos : 0 < ∏ p ∈ G, p := prod_pos fun p hp => (hG p hp).pos
  have h' : (∏ p ∈ G, p) * Nat.totient (∏ p ∈ G, p) = (∏ p ∈ G, p) * ∏ p ∈ G, (p - 1) := by
    rw [mul_comm]; exact h
  exact Nat.eq_of_mul_eq_mul_left hpos h'

/-- `φ(Q)/Q = ∏ (1 - 1/p)`. -/
theorem totient_div_prod_primes (G : Finset ℕ) (hG : ∀ p ∈ G, p.Prime) :
    (Nat.totient (∏ p ∈ G, p) : ℝ) / (∏ p ∈ G, p : ℕ) = ∏ p ∈ G, (1 - (1 : ℝ) / p) := by
  rw [totient_prod_primes G hG]
  push_cast
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have h2 : (1 : ℝ) ≤ p := by exact_mod_cast (hG p hp).one_lt.le
  rw [Nat.cast_sub (hG p hp).one_lt.le]
  field_simp
  push_cast; ring

/-- The block structure: monotone cut points `M` with `Σ_{p ∈ (M i, M (i+1)]} 1/p ≥ B`. -/
theorem blocks (B : ℝ) : ∃ M : ℕ → ℕ, Monotone M ∧
    ∀ i, B ≤ ∑ p ∈ (Ioc (M i) (M (i + 1))).filter Nat.Prime, (1 : ℝ) / p := by
  choose g hg1 hg2 using prime_block B
  let M : ℕ → ℕ := fun i => Nat.rec 0 (fun _ Mi => g Mi) i
  refine ⟨M, monotone_nat_of_le_succ fun i => hg1 (M i), fun i => hg2 (M i)⟩

/-- **Key count.** If the groups `G_i = primes in (M i, M (i+1)]`, `i ≤ k`, are disjoint, every `x`
with at most `k` divisors in `[2, M (k+1)]` is coprime to some `Q_i`. -/
theorem fewSet_subset (M : ℕ → ℕ) (hM : Monotone M) (N k : ℕ) :
    fewSet N (M (k + 1)) k ⊆ (range (k + 1)).biUnion
      (fun i => (range (N + 1)).filter (fun x => (∏ p ∈ (Ioc (M i) (M (i + 1))).filter Nat.Prime, p).Coprime x)) := by
  classical
  intro x hx
  simp only [fewSet, mem_filter, mem_range] at hx
  simp only [mem_biUnion, mem_range, mem_filter]
  by_contra hcon
  push Not at hcon
  have hdiv : ∀ i < k + 1, ∃ p ∈ (Ioc (M i) (M (i + 1))).filter Nat.Prime, p ∣ x := by
    intro i hi
    have hnc : ¬ (∏ p ∈ (Ioc (M i) (M (i + 1))).filter Nat.Prime, p).Coprime x :=
      fun h => hcon i hi hx.1 h
    rw [Nat.coprime_prod_left_iff] at hnc
    push Not at hnc
    obtain ⟨p, hp, hpx⟩ := hnc
    refine ⟨p, hp, ?_⟩
    have hpp := (mem_filter.mp hp).2
    by_contra hnd
    exact hpx ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hnd)
  choose! g hgG hgd using hdiv
  have hinj : Set.InjOn g (range (k + 1)) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have hi' := hgG i hi; have hj' := hgG j hj
    simp only [mem_filter, mem_Ioc] at hi' hj'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hM (show i + 1 ≤ j by omega); rw [hij] at hi'; omega
    · have := hM (show j + 1 ≤ i by omega); rw [hij] at hi'; omega
  have hmaps : ∀ i ∈ range (k + 1), g i ∈ (Icc 2 (M (k + 1))).filter (fun d => d ∣ x) := by
    intro i hi
    rw [mem_range] at hi
    have hgi := hgG i hi
    simp only [mem_filter, mem_Ioc] at hgi
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨hgi.2.two_le, hgi.1.2.trans (hM (show i + 1 ≤ k + 1 by omega))⟩, hgd i hi⟩
  have := card_le_card_of_injOn g hmaps hinj
  rw [card_range] at this
  omega

lemma occ_small_le {v : ℕ} (hv : v < 3) (N : ℕ) : occ N v ≤ 3 := by
  unfold occ
  calc ((range (N + 1)).filter (fun j => F j = v)).card ≤ (range 3).card := by
        apply card_le_card; intro j hj
        simp only [mem_filter, mem_range] at hj ⊢
        by_contra h3
        have := three_le_F (n := j) (by omega); omega
    _ = 3 := card_range 3

/-- **Density zero of every value**: for every `v` and `ε > 0`, eventually `occ N v ≤ ε N`. -/
theorem density_zero (v : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0, ∀ N ≥ N0, (occ N v : ℝ) ≤ ε * N := by
  classical
  rcases lt_or_ge v 3 with hv | hv
  · obtain ⟨N0, hN0⟩ := exists_nat_ge (3 / ε)
    refine ⟨N0, fun N hN => ?_⟩
    have h3 : (occ N v : ℝ) ≤ 3 := by exact_mod_cast occ_small_le hv N
    have : 3 / ε ≤ N := hN0.trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hε] at this; linarith
  set k := v - 3
  set c : ℝ := ε / (2 * (k + 1))
  have hc : 0 < c := by positivity
  obtain ⟨M, hMm, hMs⟩ := blocks (1 / c)
  set z := M (k + 1)
  set G : ℕ → Finset ℕ := fun i => (Ioc (M i) (M (i + 1))).filter Nat.Prime
  have hGp : ∀ i, ∀ p ∈ G i, p.Prime := fun i p hp => (mem_filter.mp hp).2
  set Q : ℕ → ℕ := fun i => ∏ p ∈ G i, p
  have hQ1 : ∀ i, 1 ≤ Q i := fun i => prod_pos fun p hp => (hGp i p hp).pos
  obtain ⟨C, hC⟩ := occ_le_few' z v hv
  set K0 : ℝ := ∑ i ∈ range (k + 1), (Q i : ℝ)
  -- per-group bound
  have hgroup : ∀ i N, (#{x ∈ range (N + 1) | (Q i).Coprime x} : ℝ) ≤ (N + 1) * c + Q i := by
    intro i N
    have h1 := card_coprime_le (Q i) N (hQ1 i)
    have hQpos : (0 : ℝ) < Q i := by exact_mod_cast hQ1 i
    have hratio : (Nat.totient (Q i) : ℝ) / Q i ≤ c := by
      have e := totient_div_prod_primes (G i) (hGp i)
      have hpb := prod_le_of_sum (G i) (hGp i)
      have hS := hMs i
      have hS0 : (0 : ℝ) ≤ ∑ p ∈ G i, (1 : ℝ) / p := sum_nonneg fun p _ => by positivity
      calc (Nat.totient (Q i) : ℝ) / Q i = ∏ p ∈ G i, (1 - (1 : ℝ) / p) := e
        _ ≤ 1 / (1 + ∑ p ∈ G i, (1 : ℝ) / p) := hpb
        _ ≤ 1 / (1 + 1 / c) := by
            apply one_div_le_one_div_of_le (by positivity); linarith
        _ ≤ c := by
            rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
    have hφQ : (Nat.totient (Q i) : ℝ) ≤ Q i := by exact_mod_cast Nat.totient_le (Q i)
    have hdiv : (((N + 1) / Q i : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / Q i := by
      have := Nat.cast_div_le (m := N + 1) (n := Q i) (α := ℝ); push_cast at this; exact this
    calc (#{x ∈ range (N + 1) | (Q i).Coprime x} : ℝ)
        ≤ ((((N + 1) / Q i : ℕ) : ℝ) + 1) * Nat.totient (Q i) := by exact_mod_cast h1
      _ ≤ (((N : ℝ) + 1) / Q i + 1) * Nat.totient (Q i) := by gcongr
      _ = ((N : ℝ) + 1) * ((Nat.totient (Q i) : ℝ) / Q i) + Nat.totient (Q i) := by
          field_simp
      _ ≤ (N + 1) * c + Q i := by gcongr
  -- total bound
  have htot : ∀ N, (occ N v : ℝ) ≤ C + K0 + (N + 1) * (ε / 2) := by
    intro N
    have hfew : (fewSet N z k).card ≤ ∑ i ∈ range (k + 1), #{x ∈ range (N + 1) | (Q i).Coprime x} :=
      (card_le_card (fewSet_subset M hMm N k)).trans card_biUnion_le
    have h1 : (occ N v : ℝ) ≤ C + (fewSet N z k).card := by exact_mod_cast hC N
    have h2 : ((fewSet N z k).card : ℝ) ≤ ∑ i ∈ range (k + 1), ((N + 1) * c + Q i) := by
      calc ((fewSet N z k).card : ℝ) ≤ ∑ i ∈ range (k + 1), (#{x ∈ range (N + 1) | (Q i).Coprime x} : ℝ) := by
            exact_mod_cast hfew
        _ ≤ _ := sum_le_sum fun i _ => hgroup i N
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h2
    have hk : ((k : ℝ) + 1) * ((N + 1) * c) = (N + 1) * (ε / 2) := by
      simp only [c]; field_simp
    push_cast at h2
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_ge (2 * (C + K0 + ε) / ε)
  refine ⟨N0, fun N hN => ?_⟩
  have hNr : 2 * (C + K0 + ε) / ε ≤ N := hN0.trans (by exact_mod_cast hN)
  rw [div_le_iff₀ hε] at hNr
  have := htot N
  nlinarith

end FactorCounting
