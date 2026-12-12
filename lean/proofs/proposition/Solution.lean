import Target

def Lagneau.pair : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (2, 1)
    (fun _ p => (p.2, p.1 + p.2))

theorem Lagneau.pair_cast (n : ℕ) :
    ((Lagneau.pair n).1 : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n ∧
    ((Lagneau.pair n).2 : ℤ) = 2 * (Nat.fib (n + 2) : ℤ) - Nat.fib (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Lagneau.pair n).2 : ℤ) = 2 * (Nat.fib (n + 2) : ℤ) - Nat.fib (n + 1) ∧
      (((Lagneau.pair n).1 + (Lagneau.pair n).2 : ℕ) : ℤ) =
        2 * (Nat.fib (n + 3) : ℤ) - Nat.fib (n + 2)
    refine ⟨ih.2, ?_⟩
    have h₃ : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      Nat.fib_add_two (n := n + 1)
    rw [Nat.cast_add, ih.1, ih.2, h₃, Nat.fib_add_two (n := n)]
    push_cast
    ring

theorem Lagneau.cassini (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) * Nat.fib n -
      (Nat.fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (Nat.fib (n + 2) : ℤ) ^ 2 - (Nat.fib (n + 2) : ℤ) * Nat.fib (n + 1) -
      (Nat.fib (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1)
    rw [pow_succ (-1 : ℤ) n, ← ih, Nat.fib_add_two, Nat.cast_add]
    ring

theorem Lagneau.discriminant (n : ℕ) (hn : Odd n) :
    (Lagneau.pair n).1 ^ 2 + 1 + 3 = 5 * Nat.fib n ^ 2 := by
  have hc := Lagneau.cassini n
  rw [hn.neg_one_pow] at hc
  have h : ((Lagneau.pair n).1 : ℤ) ^ 2 + 1 + 3 = 5 * (Nat.fib n : ℤ) ^ 2 := by
    rw [(Lagneau.pair_cast n).1]
    linear_combination 4 * hc
  exact_mod_cast h

theorem Lagneau.tripling (n : ℕ) (hn : Odd n) :
    Nat.fib (3 * n) = Nat.fib n * ((Lagneau.pair n).1 ^ 2 + 1) := by
  have hprev : Int.fib ((n : ℤ) - 1) = (Nat.fib (n + 1) : ℤ) - Nat.fib n := by
    have h := Int.fib_add_two ((n : ℤ) - 1)
    have h₁ : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
    have h₂ : (n : ℤ) - 1 + 2 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h₁, h₂, Int.fib_natCast, Int.fib_natCast] at h
    linarith
  have hdbl : Nat.fib (2 * n) = Nat.fib n * (Lagneau.pair n).1 := by
    rw [Nat.fib_two_mul]
    congr 1
    have hle := Nat.fib_le_fib_succ (n := n)
    exact_mod_cast (show ((2 * Nat.fib (n + 1) - Nat.fib n : ℕ) : ℤ) = (Lagneau.pair n).1 by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, (Lagneau.pair_cast n).1]
      norm_num)
  have hsum := Int.fib_add (n : ℤ) ((2 * n : ℕ) : ℤ)
  rw [show (n : ℤ) + ((2 * n : ℕ) : ℤ) = ((3 * n : ℕ) : ℤ) by push_cast; ring,
    ← Int.natCast_succ, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast,
    hprev, hdbl, Nat.fib_two_mul_add_one] at hsum
  push_cast at hsum
  have hc := Lagneau.cassini n
  rw [hn.neg_one_pow] at hc
  have h : (Nat.fib (3 * n) : ℤ) = Nat.fib n * (((Lagneau.pair n).1 : ℤ) ^ 2 + 1) := by
    rw [(Lagneau.pair_cast n).1, hsum, (Lagneau.pair_cast n).1]
    linear_combination -(Nat.fib n : ℤ) * hc
  exact_mod_cast h

theorem Lagneau.count_two (n : ℕ) (hn : Odd n) (h3 : ¬ 3 ∣ n) :
    Set.ncard {d : ℕ | 0 < d ∧ d ∣ (Lagneau.pair n).1 ^ 2 + 1 ∧
      ∃ k : ℕ, Nat.fib k = d} = 2 := by
  let M := (Lagneau.pair n).1 ^ 2 + 1
  have hd : M + 3 = 5 * Nat.fib n ^ 2 := Lagneau.discriminant n hn
  have ht : Nat.fib (3 * n) = Nat.fib n * M := Lagneau.tripling n hn
  have hnmod : n % 2 = 1 := by
    rcases hn with ⟨k, hk⟩
    omega
  have hF3 : Nat.Coprime (Nat.fib n) 3 := by
    change Nat.gcd (Nat.fib n) (Nat.fib 4) = 1
    rw [← Nat.fib_gcd]
    have hg := Nat.gcd_dvd_right n 4
    have hgn := Nat.gcd_dvd_left n 4
    obtain ⟨i, hi, hpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show Nat.gcd n 4 ∣ 2 ^ 2 from hg)
    have hg1 : Nat.gcd n 4 = 1 := by
      interval_cases i <;> norm_num at hpow <;> rw [hpow] at hgn ⊢ <;> omega
    rw [hg1]
    decide
  have hF2 : ¬ 2 ∣ Nat.fib n := by
    intro h
    have hg : Nat.gcd (Nat.fib n) (Nat.fib 3) = 2 :=
      Nat.gcd_eq_right (show Nat.fib 3 ∣ Nat.fib n from h)
    rw [← Nat.fib_gcd] at hg
    have hdiv := Nat.gcd_dvd_right n 3
    have hdivn := Nat.gcd_dvd_left n 3
    have hg1 : Nat.gcd n 3 = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
      · exact h
      · exact (h3 (h ▸ hdivn)).elim
    rw [hg1] at hg
    contradiction
  have hM2 : 2 ∣ M := by
    have hf := Nat.mod_lt (Nat.fib n) (by decide : 0 < 2)
    have hfmod : Nat.fib n % 2 = 1 := by omega
    have he := congrArg (fun x : ℕ => x % 2) hd
    rw [Nat.add_mod M 3 2, Nat.mul_mod 5 (Nat.fib n ^ 2) 2, Nat.pow_mod, hfmod] at he
    norm_num at he
    omega
  have hcop : Nat.Coprime (Nat.fib n) M := by
    let g := Nat.gcd (Nat.fib n) M
    have hgf : g ∣ Nat.fib n := Nat.gcd_dvd_left _ _
    have hgM : g ∣ M := Nat.gcd_dvd_right _ _
    have hgr : g ∣ 5 * Nat.fib n ^ 2 := dvd_mul_of_dvd_right (dvd_pow hgf (by decide)) _
    have hsum : g ∣ M + 3 := hd ▸ hgr
    have hg3 : g ∣ 3 := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hsum hgM
    exact Nat.eq_one_of_dvd_coprimes hF3 hgf hg3
  have hset : {d : ℕ | 0 < d ∧ d ∣ M ∧ ∃ k : ℕ, Nat.fib k = d} = {1, 2} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpos, hdvd, k, rfl⟩
      have hgf : Nat.fib (Nat.gcd k n) = 1 := by
        rw [Nat.fib_gcd]
        exact Nat.eq_one_of_dvd_coprimes hcop (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_left _ _) hdvd)
      have hglt : Nat.gcd k n < 3 := by
        by_contra! hh
        have hf : 2 ≤ Nat.fib (Nat.gcd k n) := Nat.fib_mono hh
        rw [hgf] at hf
        omega
      have hg1 : Nat.gcd k n = 1 := by
        have hgn := Nat.gcd_dvd_right k n
        have hgpos : 0 < Nat.gcd k n :=
          Nat.pos_of_dvd_of_pos hgn (by omega)
        interval_cases h : Nat.gcd k n <;> omega
      have hkn : Nat.Coprime k n := hg1
      have hgd : Nat.gcd k (3 * n) ∣ 3 :=
        (hkn.coprime_dvd_left (Nat.gcd_dvd_left k (3 * n))).dvd_of_dvd_mul_right
          (Nat.gcd_dvd_right k (3 * n))
      have hdf : Nat.fib k ∣ Nat.fib (3 * n) := ht ▸ dvd_mul_of_dvd_right hdvd _
      have hf2 : Nat.fib k ∣ Nat.fib 3 := by
        have hf := Nat.fib_dvd _ _ hgd
        rwa [Nat.fib_gcd, Nat.gcd_eq_left hdf] at hf
      exact (Nat.dvd_prime Nat.prime_two).mp hf2
    · rintro (rfl | rfl)
      · exact ⟨by decide, one_dvd M, 1, by decide⟩
      · exact ⟨by decide, hM2, 3, by decide⟩
  change Set.ncard {d : ℕ | 0 < d ∧ d ∣ M ∧ ∃ k : ℕ, Nat.fib k = d} = 2
  rw [hset, Set.ncard_pair (by decide : (1 : ℕ) ≠ 2)]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  exact ⟨Lagneau.count_two (6 * n + 1) (by exact ⟨3 * n, by omega⟩) (by omega),
    Lagneau.count_two (6 * n + 5) (by exact ⟨3 * n + 2, by omega⟩) (by omega)⟩
