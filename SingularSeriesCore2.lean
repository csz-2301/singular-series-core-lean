import Mathlib

/-!
# Singular series core for PythagoreanShiftMidEdgeOverlap

> **v2（第二次）** — 2026-12-08 新建。本文件是第二次尝试：修复 v1（`SingularSeriesCore.lean`，保持不动）的 9 个编译错误。perPrime_le 在 v1 已实测通过。

The per-scale inequality hC' (`|left|·|right| ≤ 4·|mid|·|inter|`) is a four-prime
correlation statement. Its algebraic heart is a LOCAL factor comparison.

Fix N, k with 30 ∣ k and a prime p. Working mod p, the "mid" conditions on a are
`a ≢ 32k²` and `a ≢ N − 18k²`; let L = {32k² mod p, (N − 18k²) mod p}. Then

* `left` adds the condition `a ≢ 0`,
* `right` adds the condition `a ≢ N`,
* `inter` adds both.

Put s2 = |L|, s3' = |L ∪ {0}|, s3'' = |L ∪ {N}|, s4 = |L ∪ {0, N}|. The local ratio
is ρ_p = (p − s3')(p − s3'') / ((p − s2)(p − s4)).

Main results:

* `perPrime_le` — for every prime p and 30 ∣ k:
  `(p − s3')(p − s3'') ≤ (1 + c_p)·(p − s2)(p − s4)` where `c_p = 0` for p ≤ 5 and
  `c_p = 2/(p−2)²` for p ≥ 7.  (For p ∈ {2,3,5} the residues 0 and N mod p already
  lie in L, so both sides are equal.)

* `core_product_le_four` — multiplying over all primes p ≤ z:
  `∏ (p − s3')(p − s3'') ≤ 4 · ∏ (p − s2)(p − s4)`.
  The constant 4 in hC' comes from here: the per-prime excess is at most
  `2/(p−2)²`, whose sum telescopes to 1/2, and `∏(1 + c_p) ≤ 1/(1 − Σc_p) ≤ 2 < 4`.

Everything in this file is elementary (no PNT, no integrals, no exp).

## Interface to hC' (what remains)

The four counts |left|, |right|, |mid|, |inter| must factor through these local
products with controlled errors:

* upper bound sieve for the 3-prime counts |left|, |right|,
* lower bound sieve for the 4-prime count |inter|,

with matching main terms (singular series × smooth density). Given those, the
local core above yields hC'. That analytic step is where the sieve infrastructure
(Mathlib's Selberg upper bound sieve plus a lower bound sieve) enters.
-/

namespace PythagoreanShiftCore

open Finset

/-- The residue of `32 * k ^ 2` mod `p`. -/
def xs (k p : ℕ) : ℕ := (32 * k ^ 2) % p

/-- The residue of `N − 18 * k ^ 2` mod `p` (written so it is correct even when
`N < 18 * k ^ 2`). -/
def ys (N k p : ℕ) : ℕ := (N % p + (p - (18 * k ^ 2) % p)) % p

/-- |{32k² mod p, (N−18k²) mod p}| — the two "mid" residue classes. -/
def s2 (N k p : ℕ) : ℕ := ({xs k p, ys N k p} : Finset ℕ).card

/-- |mid ∪ {a ≡ 0 mod p}|. -/
def s3 (N k p : ℕ) : ℕ := ({xs k p, ys N k p, 0} : Finset ℕ).card

/-- |mid ∪ {a ≡ N mod p}|. -/
def s3' (N k p : ℕ) : ℕ := ({xs k p, ys N k p, N % p} : Finset ℕ).card

/-- |mid ∪ {a ≡ 0} ∪ {a ≡ N}|. -/
def s4 (N k p : ℕ) : ℕ := ({xs k p, ys N k p, 0, N % p} : Finset ℕ).card

/-- The per-prime excess constant: 0 for p ≤ 5, `2/(p−2)²` for p ≥ 7. -/
noncomputable def c (p : ℕ) : ℝ := if p ≤ 5 then 0 else 2 / ((p - 2) ^ 2 : ℝ)

/-- The identity `(1 + 2/D)·R = (D+2)·R/D` for `D ≠ 0`. -/
theorem one_add_two_div (D R : ℝ) (hD : D ≠ 0) :
    (1 + 2 / D) * R = (D + 2) * R / D := by
  field_simp

/-! ### Arithmetic core (all in ℝ, polynomial form) -/

theorem lemmaA {p : ℝ} (hp : 7 ≤ p) :
    (p - 2) ^ 2 * (p - 2) ^ 2 ≤ ((p - 2) ^ 2 + 2) * (p - 1) * (p - 3) := by
  have h25 : (25 : ℝ) ≤ (p - 2) ^ 2 := by
    have h1 : (5 : ℝ) ≤ p - 2 := by linarith
    nlinarith [h1]
  nlinarith [h25, sq_nonneg (p - 2), sq_nonneg (p - 1), sq_nonneg (p - 3)]

theorem lemmaB {p : ℝ} (hp : 7 ≤ p) :
    (p - 3) ^ 2 * (p - 2) ^ 2 ≤ ((p - 2) ^ 2 + 2) * (p - 2) * (p - 4) := by
  have hzero : (0 : ℝ) ≤ 2 * (p - 3) ^ 2 - (p - 2) ^ 2 - 2 := by
    have h1 : (0 : ℝ) ≤ p - 6 := by linarith
    have h2 : (0 : ℝ) ≤ p - 2 := by linarith
    nlinarith [h1, h2]
  nlinarith [hzero, sq_nonneg (p - 3), sq_nonneg (p - 2), sq_nonneg (p - 4)]

/-- The combinatorial core: any four cardinalities arising as
  s2 = |{x,y}|, s3' = |{x,y,0}|, s3'' = |{x,y,n}|, s4 = |{x,y,0,n}| satisfy the
  per-prime inequality. The constraints cut out exactly the realizable tuples. -/
theorem arithPerPrime {p : ℝ} (hp : 7 ≤ p) (s2 s3 s3' s4 : ℕ)
    (h1 : 1 ≤ s2) (h2 : s2 ≤ 2)
    (h3a : s2 ≤ s3) (h3b : s3 ≤ s2 + 1)
    (h4a : s2 ≤ s3') (h4b : s3' ≤ s2 + 1)
    (h5a : s3 ≤ s4) (h5b : s3' ≤ s4)
    (h5c : s4 ≤ s3 + 1) (h5d : s4 ≤ s3' + 1)
    (h6 : s4 ≤ s3 + s3' - s2) :
    (p - (s3 : ℝ)) * (p - (s3' : ℝ)) * (p - 2) * (p - 2)
      ≤ ((p - 2) * (p - 2) + 2) * (p - (s2 : ℝ)) * (p - (s4 : ℝ)) := by
  have hp' : (7 : ℝ) ≤ p := hp
  have hA : (0 : ℝ) ≤ p - 1 := by linarith
  have hB : (0 : ℝ) ≤ p - 2 := by linarith
  have hC : (0 : ℝ) ≤ p - 3 := by linarith
  have hD : (0 : ℝ) ≤ p - 4 := by linarith
  have hs2 : s2 = 1 ∨ s2 = 2 := by omega
  rcases hs2 with hs2 | hs2
  · -- s2 = 1
    have hs3 : s3 = 1 ∨ s3 = 2 := by omega
    rcases hs3 with hs3 | hs3
    · -- s3 = 1
      have hs3' : s3' = 1 ∨ s3' = 2 := by omega
      rcases hs3' with hs3' | hs3'
      · -- (1,1,1,1)
        have hs4 : s4 = s3 ∨ s4 = s3 + 1 := by omega
        rcases hs4 with hs4 | hs4
        · rw [hs4, hs3, hs3', hs2]
          norm_num; nlinarith [hp', sq_nonneg (p - 1), sq_nonneg (p - 2)]
        · omega
      · -- (1,1,2,2)  [s4 = s3 + 1 branch]
        have hs4 : s4 = s3 ∨ s4 = s3 + 1 := by omega
        rcases hs4 with hs4 | hs4
        · omega
        · rw [hs4, hs3, hs3', hs2]
          norm_num; nlinarith [hp', sq_nonneg (p - 1), sq_nonneg (p - 2)]
    · -- s3 = 2
      have hs3' : s3' = 1 ∨ s3' = 2 := by omega
      rcases hs3' with hs3' | hs3'
      · -- (1,2,1,2)
        have hs4 : s4 = s3 ∨ s4 = s3 + 1 := by omega
        rcases hs4 with hs4 | hs4
        · rw [hs4, hs3, hs3', hs2]
          norm_num; nlinarith [hp', sq_nonneg (p - 1), sq_nonneg (p - 2)]
        · omega
      · -- (1,2,2,2) and (1,2,2,3)
        have hs4 : s4 = s3 ∨ s4 = s3 + 1 := by omega
        rcases hs4 with hs4 | hs4
        · rw [hs4, hs3, hs3', hs2]
          norm_num; nlinarith [hp', sq_nonneg (p - 1), sq_nonneg (p - 2)]
        rw [hs4, hs3, hs3', hs2]; norm_num; nlinarith [lemmaA hp]
  · -- s2 = 2
    have hs3 : s3 = 2 ∨ s3 = 3 := by omega
    rcases hs3 with hs3 | hs3
    · -- s3 = 2
      have hs3' : s3' = 2 ∨ s3' = 3 := by omega
      rcases hs3' with hs3' | hs3'
      · -- (2,2,2,2)
        have hs4 : s4 = s3 ∨ s4 = s3 + 1 := by omega
        rcases hs4 with hs4 | hs4
        · rw [hs4, hs3, hs3', hs2]
          norm_num; nlinarith [hp', sq_nonneg (p - 2)]
        · omega
      · -- (2,2,3,3)  [s4 = s3 + 1 branch]
        have hs4 : s4 = s3 ∨ s4 = s3 + 1 := by omega
        rcases hs4 with hs4 | hs4
        · omega
        · rw [hs4, hs3, hs3', hs2]
          norm_num; nlinarith [hp', sq_nonneg (p - 2), sq_nonneg (p - 3)]
    · -- s3 = 3
      have hs3' : s3' = 2 ∨ s3' = 3 := by omega
      rcases hs3' with hs3' | hs3'
      · -- (2,3,2,3)
        have hs4 : s4 = s3 ∨ s4 = s3 + 1 := by omega
        rcases hs4 with hs4 | hs4
        · rw [hs4, hs3, hs3', hs2]
          norm_num; nlinarith [hp', sq_nonneg (p - 2), sq_nonneg (p - 3)]
        · omega
      · -- (2,3,3,3) and (2,3,3,4)
        have hs4 : s4 = s3 ∨ s4 = s3 + 1 := by omega
        rcases hs4 with hs4 | hs4
        · rw [hs4, hs3, hs3', hs2]
          norm_num; nlinarith [hp', sq_nonneg (p - 2), sq_nonneg (p - 3)]
        · rw [hs4, hs3, hs3', hs2]; norm_num; nlinarith [lemmaB hp]

/-! ### Cardinality constraints -/

theorem card_constraints (x y n : ℕ) :
    1 ≤ ({x, y} : Finset ℕ).card ∧ ({x, y} : Finset ℕ).card ≤ 2 ∧
    ({x, y} : Finset ℕ).card ≤ ({x, y, 0} : Finset ℕ).card ∧
    ({x, y, 0} : Finset ℕ).card ≤ ({x, y} : Finset ℕ).card + 1 ∧
    ({x, y} : Finset ℕ).card ≤ ({x, y, n} : Finset ℕ).card ∧
    ({x, y, n} : Finset ℕ).card ≤ ({x, y} : Finset ℕ).card + 1 ∧
    ({x, y, 0} : Finset ℕ).card ≤ ({x, y, 0, n} : Finset ℕ).card ∧
    ({x, y, 0, n} : Finset ℕ).card ≤ ({x, y, 0} : Finset ℕ).card + 1 ∧
    ({x, y, n} : Finset ℕ).card ≤ ({x, y, 0, n} : Finset ℕ).card ∧
    ({x, y, 0, n} : Finset ℕ).card ≤ ({x, y, n} : Finset ℕ).card + 1 ∧
    ({x, y, 0, n} : Finset ℕ).card ≤
      ({x, y, 0} : Finset ℕ).card + ({x, y, n} : Finset ℕ).card - ({x, y} : Finset ℕ).card := by
  have hE1 : ({x, y, 0} : Finset ℕ) = insert 0 {x, y} := by ext a; simp; tauto
  have hE2 : ({x, y, n} : Finset ℕ) = insert n {x, y} := by ext a; simp; tauto
  have hE3 : ({x, y, 0, n} : Finset ℕ) = insert n {x, y, 0} := by ext a; simp; tauto
  have hE4 : ({x, y, 0, n} : Finset ℕ) = insert 0 {x, y, n} := by ext a; simp; tauto
  have h1 : ({x, y} : Finset ℕ).card ≤ ({x, y, 0} : Finset ℕ).card := by
    rw [hE1]
    exact Finset.card_mono (a := {x, y}) (b := insert 0 {x, y})
      (Finset.subset_insert (a := 0) (s := {x, y}))
  have h2 : ({x, y} : Finset ℕ).card ≤ ({x, y, n} : Finset ℕ).card := by
    rw [hE2]
    exact Finset.card_mono (a := {x, y}) (b := insert n {x, y})
      (Finset.subset_insert (a := n) (s := {x, y}))
  have h3 : ({x, y, 0} : Finset ℕ).card ≤ ({x, y, 0, n} : Finset ℕ).card := by
    rw [hE3]
    exact Finset.card_mono (a := {x, y, 0}) (b := insert n {x, y, 0})
      (Finset.subset_insert (a := n) (s := {x, y, 0}))
  have h4 : ({x, y, n} : Finset ℕ).card ≤ ({x, y, 0, n} : Finset ℕ).card := by
    rw [hE4]
    exact Finset.card_mono (a := {x, y, n}) (b := insert 0 {x, y, n})
      (Finset.subset_insert (a := 0) (s := {x, y, n}))
  have h5 : ({x, y, 0, n} : Finset ℕ).card ≤
      ({x, y, 0} : Finset ℕ).card + ({x, y, n} : Finset ℕ).card - ({x, y} : Finset ℕ).card := by
    have hA : ({x, y, 0, n} : Finset ℕ) = {x, y, 0} ∪ {x, y, n} := by
      ext a
      rw [hE3, hE2]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hA, Finset.card_union]
    have hI : ({x, y} : Finset ℕ) ⊆ ({x, y, 0} : Finset ℕ) ∩ ({x, y, n} : Finset ℕ) := by
      rw [hE1, hE2]
      exact Finset.subset_inter
        (Finset.subset_insert (a := 0) (s := {x, y}))
        (Finset.subset_insert (a := n) (s := {x, y}))
    have hI' : (({x, y, 0} : Finset ℕ) ∩ ({x, y, n} : Finset ℕ)).card ≥ ({x, y} : Finset ℕ).card :=
      Finset.card_mono (a := {x, y}) (b := {x, y, 0} ∩ {x, y, n}) hI
    omega
  have hE5 : ({x, y} : Finset ℕ) = insert y {x} := by ext a; simp; tauto
  have h6 : ({x, y} : Finset ℕ).card ≥ 1 := by
    rw [hE5, Finset.card_insert_eq_ite]
    have hc : ({x} : Finset ℕ).card = 1 := rfl
    split_ifs <;> linarith [hc]
  have h7 : ({x, y} : Finset ℕ).card ≤ 2 := by
    rw [hE5, Finset.card_insert_eq_ite]
    have hc : ({x} : Finset ℕ).card = 1 := rfl
    split_ifs <;> linarith [hc]
  have h8 : ({x, y, 0} : Finset ℕ).card ≤ ({x, y} : Finset ℕ).card + 1 := by
    rw [hE1]
    exact Finset.card_insert_le (a := 0) (s := {x, y})
  have h9 : ({x, y, n} : Finset ℕ).card ≤ ({x, y} : Finset ℕ).card + 1 := by
    rw [hE2]
    exact Finset.card_insert_le (a := n) (s := {x, y})
  have h10 : ({x, y, 0, n} : Finset ℕ).card ≤ ({x, y, 0} : Finset ℕ).card + 1 := by
    rw [hE3]
    exact Finset.card_insert_le (a := n) (s := {x, y, 0})
  have h11 : ({x, y, 0, n} : Finset ℕ).card ≤ ({x, y, n} : Finset ℕ).card + 1 := by
    rw [hE4]
    exact Finset.card_insert_le (a := 0) (s := {x, y, n})
  exact ⟨h6, h7, h1, h8, h2, h9, h3, h10, h4, h11, h5⟩

/-! ### Per-prime inequality -/

theorem perPrime_le (N k p : ℕ) (hp : p.Prime) (hk : 30 ∣ k) :
    ((p : ℝ) - (s3 N k p : ℝ)) * ((p : ℝ) - (s3' N k p : ℝ))
      ≤ (1 + c p) * ((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ)) := by
  by_cases h5 : p ≤ 5
  · -- small primes: 30 ∣ k forces both mid residues into {0, N mod p}
    have hp2 : 2 ≤ p := hp.two_le
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    have hpd : p ∣ 30 := by
      rcases hcases with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact absurd hp (by decide)
      · norm_num
    have hpk : p ∣ k := hpd.trans hk
    obtain ⟨m, hk⟩ := hpk
    have hdvd32 : p ∣ 32 * k ^ 2 := by rw [hk]; exact ⟨32 * p * m ^ 2, by ring⟩
    have hdvd18 : p ∣ 18 * k ^ 2 := by rw [hk]; exact ⟨18 * p * m ^ 2, by ring⟩
    have hx0 : xs k p = 0 := by
      rw [xs, Nat.dvd_iff_mod_eq_zero.mp hdvd32]
    have hys : ys N k p = N % p := by
      rw [ys, Nat.dvd_iff_mod_eq_zero.mp hdvd18]
      simp [Nat.add_mod, Nat.mod_self, Nat.mod_mod]
    -- all four sets equal {0, N % p}
    have heq4 : ({xs k p, ys N k p} : Finset ℕ) = ({0, N % p} : Finset ℕ) := by
      rw [hx0, hys]
    have heq3 : ({xs k p, ys N k p, 0} : Finset ℕ) = ({0, N % p} : Finset ℕ) := by
      rw [hx0, hys]
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have heq2 : ({xs k p, ys N k p, N % p} : Finset ℕ) = ({0, N % p} : Finset ℕ) := by
      rw [hx0, hys]
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have heq : ({xs k p, ys N k p, 0, N % p} : Finset ℕ) = ({0, N % p} : Finset ℕ) := by
      rw [hx0, hys]
      ext a
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hcard2 : s2 N k p = ({0, N % p} : Finset ℕ).card := by
      unfold s2; rw [hx0, hys]
    have hcard3 : s3 N k p = ({0, N % p} : Finset ℕ).card := by
      unfold s3; rw [hx0, hys]; exact congrArg Finset.card (Finset.ext (fun a => by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
    have hcard3' : s3' N k p = ({0, N % p} : Finset ℕ).card := by
      unfold s3'; rw [hx0, hys]; exact congrArg Finset.card (Finset.ext (fun a => by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
    have hcard4 : s4 N k p = ({0, N % p} : Finset ℕ).card := by
      unfold s4; rw [hx0, hys]; exact congrArg Finset.card (Finset.ext (fun a => by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
    rw [hcard2, hcard3, hcard3', hcard4]
    have hc0 : c p = 0 := by
      rw [c]
      simp [h5]
    rw [hc0]
    exact le_of_eq (by ring)
  · have h6 : p ≠ 6 := by rintro rfl; exact absurd hp (by norm_num)
    have h7 : 7 ≤ p := by omega
    have hc := card_constraints (xs k p) (ys N k p) (N % p)
    obtain ⟨h1, h2, h3, h4, h5', h6, h7', h8, h9, h10, h11⟩ := hc
    have hmain := arithPerPrime (p := (p : ℝ)) (by exact_mod_cast h7)
      (s2 N k p) (s3 N k p) (s3' N k p) (s4 N k p)
      h1 h2 h3 h4 h5' h6 h7' h9 h8 h10 h11
    have hcp : c p = 2 / ((p : ℝ) - 2) ^ 2 := by
      rw [c, if_neg h5]
    have hDpos : (0 : ℝ) < (p : ℝ) - 2 := by
      have h7r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h7
      linarith
    have hD : (0 : ℝ) < ((p : ℝ) - 2) ^ 2 := by positivity
    have hbridge : (1 + c p) * ((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ))
        = (((p : ℝ) - 2) ^ 2 + 2) * ((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ)) / ((p : ℝ) - 2) ^ 2 :=
      by rw [hcp]; field_simp
    rw [hbridge, le_div_iff₀ hD]
    nlinarith [hmain]

/-! ### Product over primes -/

/-- If all f a ≥ 0 and the total sum is < 1, then ∏(1 + f a) ≤ 1/(1 − Σf a). -/
theorem prod_one_add_le_inv_one_sub {s : Finset ℕ} (f : ℕ → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hS : ∑ a ∈ s, f a < 1) :
    ∏ a ∈ s, (1 + f a) ≤ 1 / (1 - ∑ a ∈ s, f a) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (0 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have hSins : ∑ b ∈ insert a s, f b = f a + ∑ b ∈ s, f b := by
      rw [Finset.sum_insert ha]
    have hSsub : ∑ b ∈ s, f b < 1 - f a := by
      rw [hSins] at hS
      linarith
    have hSnonneg : (0 : ℝ) ≤ ∑ b ∈ s, f b :=
      Finset.sum_nonneg (fun b hb => hf b (by rw [Finset.mem_insert]; exact Or.inr hb))
    have hpos1 : (0 : ℝ) < 1 - ∑ b ∈ s, f b := by linarith
    have hpos2 : (0 : ℝ) < 1 - (f a + ∑ b ∈ s, f b) := by linarith
    have hstep : (1 + f a) * (1 / (1 - ∑ b ∈ s, f b))
        ≤ 1 / (1 - (f a + ∑ b ∈ s, f b)) := by
      have key : (1 + f a) * (1 - (f a + ∑ b ∈ s, f b)) ≤ 1 - ∑ b ∈ s, f b := by
        nlinarith [hfa, hSnonneg, sq_nonneg (f a)]
      rw [mul_div, div_le_div_iff₀ hpos1 hpos2]
      simp only [mul_one]
      linarith [key]
    rw [Finset.prod_insert ha]
    calc (1 + f a) * ∏ b ∈ s, (1 + f b)
        ≤ (1 + f a) * (1 / (1 - ∑ b ∈ s, f b)) :=
          mul_le_mul_of_nonneg_left (ih (fun b hb => hf b (by simp only [Finset.mem_insert]; exact Or.inr hb)) (by linarith [hSsub, hfa])) (by linarith [hfa])
      _ ≤ 1 / (1 - (f a + ∑ b ∈ s, f b)) := hstep
      _ = 1 / (1 - ∑ b ∈ insert a s, f b) := by rw [hSins]

/-- Reindexing `∑_{n ∈ [7, z]} 2/(n−2)²` as `∑_{m ∈ [5, z−2]} 2/m²`. -/
theorem reindex_sum (z : ℕ) (hz : 7 ≤ z) :
    (∑ n ∈ Icc 7 z, 2 / ((n - 2) ^ 2 : ℝ)) = ∑ m ∈ Icc 5 (z - 2), 2 / (m ^ 2 : ℝ) := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    if hz7 : z = 7 then
      rw [hz7]
      have h1 : Icc 7 7 = insert 7 (Icc 7 6) := by
        ext a; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hE : Icc 7 6 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_Icc] at ha
        omega
      rw [h1, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), hE,
        Finset.sum_empty]
      have h2 : Icc 5 (7 - 2) = insert 5 (Icc 5 4) := by
        ext a; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hE' : Icc 5 4 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_Icc] at ha
        omega
      rw [h2, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), hE',
        Finset.sum_empty]
      norm_num
    else
      have hz8 : 8 ≤ z := by omega
      have h1 : Icc 7 z = insert z (Icc 7 (z - 1)) := by
        ext a; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have h2 : Icc 5 (z - 2) = insert (z - 2) (Icc 5 (z - 3)) := by
        ext a; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : z ∉ Icc 7 (z - 1) := by rw [Finset.mem_Icc]; omega
      have hnot2 : (z - 2) ∉ Icc 5 (z - 3) := by rw [Finset.mem_Icc]; omega
      rw [h1, h2, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
      rw [ih (z - 1) (by omega) (by omega)]
      rw [show z - 1 - 2 = z - 3 by omega]
      rw [Nat.cast_sub (by omega : 2 ≤ z)]
      rfl

/-- Telescoping: `∑_{m ∈ [5, M]} (1/(m−1) − 1/m) = 1/4 − 1/M`. -/
lemma two_div (m : ℕ) (h : 2 ≤ m) :
    ((2 : ℝ) / (↑m * (↑m - 1))) = ((2 : ℝ) / (↑m - 1)) - ((2 : ℝ) / ↑m) := by
  have h1 : (0 : ℝ) < ↑m - 1 := by
    have : (1 : ℝ) < ↑m := by exact_mod_cast (by omega)
    linarith
  have h2 : (0 : ℝ) < ↑m := by exact_mod_cast (by omega)
  rw [div_sub_div (2 : ℝ) (2 : ℝ) (ne_of_gt h1) (ne_of_gt h2)]
  field_simp
  ring

theorem telescoping (M : ℕ) (hM : 5 ≤ M) :
    ((∑ m ∈ Icc 5 M, ((2 : ℝ) / (↑m * (↑m - 1))))) = (1 / 2 : ℝ) - (2 / ↑M : ℝ) := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    if hM5 : M = 5 then
      subst hM5
      have h1 : Icc 5 5 = insert 5 (Icc 5 4) := by
        ext a; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hE : Icc 5 4 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [Finset.mem_Icc] at ha
        omega
      rw [h1, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), hE,
        Finset.sum_empty]
      norm_num
    else
      have hM6 : 6 ≤ M := by omega
      have h1 : Icc 5 M = insert M (Icc 5 (M - 1)) := by
        ext a; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : M ∉ Icc 5 (M - 1) := by rw [Finset.mem_Icc]; omega
      rw [h1, Finset.sum_insert hnot]
      rw [ih (M - 1) (by omega) (by omega)]
      rw [two_div M (by omega)]
      rw [Nat.cast_sub (by omega)]
      field_simp
      ring

theorem sum_c_le_half (z : ℕ) (hz : 7 ≤ z) :
    (∑ p ∈ Nat.primesLE z, c p) ≤ 1 / 2 := by
  -- primes p ≤ 5 contribute c p = 0, so only p ≥ 7 matters
  have hsplit : (∑ p ∈ Nat.primesLE z, c p)
      = ∑ p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p), c p := by
    refine (Finset.sum_subset (fun p hp => (Finset.mem_filter.mp hp).1)
      (fun p hp hn => ?_)).symm
    rw [c]
    simp only [Finset.mem_filter] at hn
    have ⟨hpz, hprime⟩ := Nat.mem_primesLE.mp hp
    have h6 : p ≠ 6 := fun h => absurd hprime (by rw [h]; decide)
    have hnot : ¬ (7 ≤ p) := fun h7 => hn ⟨hp, h7⟩
    have hle : p ≤ 5 := by omega
    rw [if_pos hle]
  rw [hsplit]
  have hfun : ∀ p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p),
      c p ≤ 2 / ((p - 2) ^ 2 : ℝ) := by
    intro p hp
    rw [c]
    split_ifs
    · exact absurd (Finset.mem_filter.mp hp).2 (by omega)
    · rfl
  have hsub : (Nat.primesLE z).filter (fun p => 7 ≤ p) ⊆ Icc 7 z := by
    intro p hp
    have ⟨hple, h7⟩ := Finset.mem_filter.mp hp
    have ⟨hmem, hprime⟩ := Finset.mem_filter.mp hple
    have hpz' : p < z + 1 := Finset.mem_range.mp hmem
    simp only [Finset.mem_Icc]
    omega
  have h1 : ∑ p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p), c p
      ≤ ∑ n ∈ Icc 7 z, 2 / ((n - 2) ^ 2 : ℝ) := by
    have hpt : ∀ p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p),
        c p ≤ (if p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p)
          then 2 / ((p - 2) ^ 2 : ℝ) else 0) := by
      intro p hp
      rw [if_pos hp]
      exact hfun p hp
    have hzero : ∀ n ∈ Icc 7 z,
        n ∉ (Nat.primesLE z).filter (fun p => 7 ≤ p) →
        (if n ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p)
          then 2 / ((n - 2) ^ 2 : ℝ) else 0) = 0 := by
      intro n hn hnF
      exact if_neg hnF
    have hsum : ∑ p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p),
        (if p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p)
          then 2 / ((p - 2) ^ 2 : ℝ) else 0)
        = ∑ n ∈ Icc 7 z, (if n ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p)
          then 2 / ((n - 2) ^ 2 : ℝ) else 0) :=
      Finset.sum_subset hsub (fun n hn hnF => if_neg hnF)
    have hmono : ∀ n ∈ Icc 7 z,
        (if n ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p)
          then 2 / ((n - 2) ^ 2 : ℝ) else 0) ≤ 2 / ((n - 2) ^ 2 : ℝ) := by
      intro n hn
      split_ifs
      · linarith
      · positivity
    calc ∑ p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p), c p
        ≤ ∑ p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p),
            (if p ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p)
              then 2 / ((p - 2) ^ 2 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = ∑ n ∈ Icc 7 z, (if n ∈ (Nat.primesLE z).filter (fun p => 7 ≤ p)
          then 2 / ((n - 2) ^ 2 : ℝ) else 0) := hsum
      _ ≤ ∑ n ∈ Icc 7 z, 2 / ((n - 2) ^ 2 : ℝ) := Finset.sum_le_sum hmono
  have htail : ∑ n ∈ Icc 7 z, 2 / ((n - 2) ^ 2 : ℝ) ≤ 1 / 2 := by
    rw [reindex_sum z hz]
    have h2 : ∑ m ∈ Icc 5 (z - 2), 2 / (m ^ 2 : ℝ) ≤ 1 / 2 := by
      have hterm : ∀ m ∈ Icc 5 (z - 2), 2 / (m ^ 2 : ℝ) ≤ ((2 : ℝ) / (↑m * (↑m - 1))) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm2 : (0 : ℝ) < ↑m * ↑m := by exact_mod_cast (mul_pos (by omega) (by omega))
        have hmm : (0 : ℝ) < (↑m * (↑m - 1)) := by
          rw [← Nat.cast_one, ← Nat.cast_sub (by omega), ← Nat.cast_mul]
          exact_mod_cast (mul_pos (by omega) (by omega))
        have hm0 : (0 : ℝ) ≤ ↑m := by exact_mod_cast (by omega)
        rw [show (m ^ 2 : ℝ) = ↑m * ↑m from by simp only [Nat.cast_pow, pow_two]]
        exact (div_le_div_iff₀ hm2 hmm).mpr (by nlinarith [sq_nonneg (↑m - 1), hm0])
      have hT : ∑ m ∈ Icc 5 (z - 2), ((2 : ℝ) / (↑m * (↑m - 1))) ≤ 1 / 2 := by
        have := telescoping (z - 2) (by omega)
        rw [this]
        have : (0 : ℝ) ≤ 2 / ((z - 2 : ℕ) : ℝ) := by positivity
        nlinarith
      exact le_trans (Finset.sum_le_sum hterm) hT
    exact h2
  exact le_trans h1 htail

/-- **Core theorem.** The product of local ratios over all primes p ≤ z is at most 4:
  `∏ (p − s3')(p − s3'') ≤ 4 · ∏ (p − s2)(p − s4)`. -/
theorem core_product_le_four (N k z : ℕ) (hk : 30 ∣ k) (hz : 7 ≤ z) :
    (∏ p ∈ Nat.primesLE z, ((p : ℝ) - (s3 N k p : ℝ)) * ((p : ℝ) - (s3' N k p : ℝ)))
      ≤ 4 * ∏ p ∈ Nat.primesLE z, ((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ)) := by
  have hper := fun p (hp : p ∈ Nat.primesLE z) => perPrime_le N k p (Finset.mem_filter.mp hp).2 hk
  -- Every residue-card function is bounded by p: all elements of the defining
  -- sets are residues < p (or 0), so the sets sit inside `Icc 0 (p-1)`.
  have hres : ∀ p ∈ Nat.primesLE z, s2 N k p ≤ p ∧ s3 N k p ≤ p ∧ s3' N k p ≤ p ∧ s4 N k p ≤ p := by
    intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have h2le : 2 ≤ p := hprime.two_le
    have hmod1 : xs k p ≤ p - 1 := by
      have h : xs k p < p := by
        unfold xs
        exact Nat.mod_lt (32 * k ^ 2) (lt_of_lt_of_le (by norm_num) h2le)
      omega
    have hmod2 : ys N k p ≤ p - 1 := by
      unfold ys
      have h : (N % p + (p - (18 * k ^ 2) % p)) % p < p :=
        Nat.mod_lt _ (lt_of_lt_of_le (by norm_num) h2le)
      omega
    have hmod3 : N % p ≤ p - 1 := by
      have h : N % p < p := Nat.mod_lt N (lt_of_lt_of_le (by norm_num) h2le)
      omega
    have hsub2 : ({xs k p, ys N k p} : Finset ℕ) ⊆ Icc 0 (p - 1) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
    have hsub3 : ({xs k p, ys N k p, 0} : Finset ℕ) ⊆ Icc 0 (p - 1) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
    have hsub3' : ({xs k p, ys N k p, N % p} : Finset ℕ) ⊆ Icc 0 (p - 1) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
    have hsub4 : ({xs k p, ys N k p, 0, N % p} : Finset ℕ) ⊆ Icc 0 (p - 1) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_Icc]; omega
    have hs2 : s2 N k p ≤ p := by
      unfold s2
      have h := Finset.card_mono hsub2
      rw [Nat.card_Icc] at h
      omega
    have hs3 : s3 N k p ≤ p := by
      unfold s3
      have h := Finset.card_mono hsub3
      rw [Nat.card_Icc] at h
      omega
    have hs3' : s3' N k p ≤ p := by
      unfold s3'
      have h := Finset.card_mono hsub3'
      rw [Nat.card_Icc] at h
      omega
    have hs4 : s4 N k p ≤ p := by
      unfold s4
      have h := Finset.card_mono hsub4
      rw [Nat.card_Icc] at h
      omega
    exact ⟨hs2, hs3, hs3', hs4⟩
  -- pointwise nonnegativity of every local factor
  have hLnn : ∀ p ∈ Nat.primesLE z, (0 : ℝ) ≤ ((p : ℝ) - (s3 N k p : ℝ)) * ((p : ℝ) - (s3' N k p : ℝ)) := by
    intro p hp
    have ⟨hs3, hs3', _, _⟩ := hres p hp
    have h1 : (0 : ℝ) ≤ (p : ℝ) - (s3 N k p : ℝ) := by exact_mod_cast (by omega)
    have h2 : (0 : ℝ) ≤ (p : ℝ) - (s3' N k p : ℝ) := by exact_mod_cast (by omega)
    exact mul_nonneg h1 h2
  have hRnn : ∀ p ∈ Nat.primesLE z,
      (0 : ℝ) ≤ ((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ)) := by
    intro p hp
    have ⟨hs2, _, _, hs4⟩ := hres p hp
    have h1 : (0 : ℝ) ≤ (p : ℝ) - (s2 N k p : ℝ) := by exact_mod_cast (by omega)
    have h2 : (0 : ℝ) ≤ (p : ℝ) - (s4 N k p : ℝ) := by exact_mod_cast (by omega)
    exact mul_nonneg h1 h2
  have hDnn : ∀ p ∈ Nat.primesLE z, (0 : ℝ) ≤ 1 + c p := by
    intro p _
    rw [c]
    split_ifs
    · norm_num
    · have h6 : 6 ≤ p := by omega
      positivity
  have hprod : (∏ p ∈ Nat.primesLE z, ((p : ℝ) - (s3 N k p : ℝ)) * ((p : ℝ) - (s3' N k p : ℝ)))
      ≤ (∏ p ∈ Nat.primesLE z, (1 + c p))
        * ∏ p ∈ Nat.primesLE z, (((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ))) := by
    have key : ∀ t ⊆ Nat.primesLE z,
        (∏ p ∈ t, ((p : ℝ) - (s3 N k p : ℝ)) * ((p : ℝ) - (s3' N k p : ℝ)))
          ≤ (∏ p ∈ t, (1 + c p)) * ∏ p ∈ t, (((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ))) := by
      intro t ht
      induction t using Finset.induction with
        | empty => simp
        | insert p s hp ih =>
          have hmem : p ∈ Nat.primesLE z := ht (Finset.mem_insert_self p s)
          rw [Finset.prod_insert hp]
          have hRp : (0 : ℝ) ≤ ((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ)) := hRnn p hmem
          have hDp : (0 : ℝ) ≤ 1 + c p := hDnn p hmem
          have hXp : (0 : ℝ) ≤ (1 + c p) * (((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ))) :=
            mul_nonneg hDp hRp
          have hper' : ((p : ℝ) - (s3 N k p : ℝ)) * ((p : ℝ) - (s3' N k p : ℝ))
              ≤ (1 + c p) * (((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ))) :=
            (hper p hmem).trans (le_of_eq (mul_assoc (1 + c p) ((p : ℝ) - (s2 N k p : ℝ)) ((p : ℝ) - (s4 N k p : ℝ))))
          have hLprod : (0 : ℝ) ≤ ∏ q ∈ s, ((q : ℝ) - (s3 N k q : ℝ)) * ((q : ℝ) - (s3' N k q : ℝ)) :=
            Finset.prod_nonneg (fun q hq => hLnn q (ht (Finset.mem_insert_of_mem hq)))
          calc ((p : ℝ) - (s3 N k p : ℝ)) * ((p : ℝ) - (s3' N k p : ℝ)) * ∏ q ∈ s, ((q : ℝ) - (s3 N k q : ℝ)) * ((q : ℝ) - (s3' N k q : ℝ))
              ≤ ((1 + c p) * (((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ)))) * ∏ q ∈ s, ((q : ℝ) - (s3 N k q : ℝ)) * ((q : ℝ) - (s3' N k q : ℝ)) :=
                mul_le_mul_of_nonneg_right hper' hLprod
            _ ≤ ((1 + c p) * (((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ)))) *
                ((∏ q ∈ s, (1 + c q)) * ∏ q ∈ s, (((q : ℝ) - (s2 N k q : ℝ)) * ((q : ℝ) - (s4 N k q : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (ih (fun q hq => ht (Finset.mem_insert_of_mem hq))) hXp
            _ = (∏ q ∈ insert p s, (1 + c q)) * ∏ q ∈ insert p s, (((q : ℝ) - (s2 N k q : ℝ)) * ((q : ℝ) - (s4 N k q : ℝ))) := by
              rw [Finset.prod_insert hp, Finset.prod_insert hp]
              ring
    exact key (Nat.primesLE z) (le_refl (Nat.primesLE z))
  have hsum := sum_c_le_half z hz
  have hprod1 : ∏ p ∈ Nat.primesLE z, (1 + c p) ≤ 2 := by
    have h : (∏ p ∈ Nat.primesLE z, (1 + c p) : ℝ)
        ≤ 1 / (1 - ∑ p ∈ Nat.primesLE z, c p) :=
      prod_one_add_le_inv_one_sub (f := c) (fun p _ => by
        rw [c]; split_ifs <;> positivity) (lt_of_le_of_lt hsum (by norm_num))
    have h1 : (0 : ℝ) < 1 - ∑ p ∈ Nat.primesLE z, c p := by linarith
    have h2 : (0 : ℝ) < 1 - 1 / 2 := by norm_num
    have h3 : 1 - 1 / 2 ≤ 1 - ∑ p ∈ Nat.primesLE z, c p := by linarith
    have hinv' : (1 - ∑ p ∈ Nat.primesLE z, c p)⁻¹ ≤ (1 - 1 / 2)⁻¹ :=
      (inv_le_inv₀ h1 h2).mpr h3
    have hinv : 1 / (1 - ∑ p ∈ Nat.primesLE z, c p) ≤ 1 / (1 - 1 / 2) := by
      simpa using hinv'
    have hhalf : (1 / (1 - 1 / 2) : ℝ) = 2 := by norm_num
    exact le_trans h (le_trans hinv (le_of_eq hhalf))
  have hPXY : (0 : ℝ) ≤ ∏ p ∈ Nat.primesLE z, (((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ))) := by
    have key : ∀ t ⊆ Nat.primesLE z, (0 : ℝ) ≤ ∏ p ∈ t, (((p : ℝ) - (s2 N k p : ℝ)) * ((p : ℝ) - (s4 N k p : ℝ))) := by
      intro t ht
      induction t using Finset.induction with
        | empty => simp
        | insert p s hp ih =>
          rw [Finset.prod_insert hp]
          exact mul_nonneg (hRnn p (ht (Finset.mem_insert_self p s)))
            (ih (fun q hq => ht (Finset.mem_insert_of_mem hq)))
    exact key (Nat.primesLE z) (le_refl (Nat.primesLE z))
  nlinarith [hprod, hprod1, hPXY]

end PythagoreanShiftCore
