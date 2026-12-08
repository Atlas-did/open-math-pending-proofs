import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1
import Mathlib

/-!
# Agoh-Giuga step H2: the step is the open Agoh-Giuga core

Machine-checked equivalence between the step hypothesis
OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H2 and the parent reduction's
open arithmetic core OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H3
(no composite squarefree integer satisfies Korselt's criterion and Giuga's
divisibility condition).  The parent reduction file itself labels H3 the
"Open arithmetic core" of its chain toward the Agoh-Giuga conjecture, and
such a number is exactly a number that is both a Giuga number and a
Carmichael number, i.e. an Agoh-Giuga counterexample.
This file proves that the step H2 and the core H3 are logically equivalent,
so no proof of the step can be strictly easier than the open core.
-/

namespace AgohH2

/-- The step hypothesis of the reduction. -/
def Target : Prop := OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H2

/-- The parent reduction's open arithmetic core. -/
def OpenCore : Prop := OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H3

/-- p * q = (p - 1) * q + q for p >= 1. -/
private lemma mul_eq_pred_mul_add {p q : ℕ} (hp : 1 ≤ p) : p * q = (p - 1) * q + q := by
  have hsub : (p - 1) * q = p * q - q := by
    rw [Nat.sub_mul, Nat.one_mul]
  have hle : q ≤ p * q := Nat.le_mul_of_pos_left q (by omega)
  rw [hsub, Nat.sub_add_cancel hle]

/-- p * q = p * (q - 1) + p for q >= 1. -/
private lemma mul_eq_mul_pred_add {p q : ℕ} (hq : 1 ≤ q) : p * q = p * (q - 1) + p := by
  have hsub : p * (q - 1) = p * q - p := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hle : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
  rw [hsub, Nat.sub_add_cancel hle]

/-- Three distinct prime factors force the number to exceed one. -/
private lemma one_lt_of_card {n : ℕ} (h : 3 ≤ n.primeFactors.card) : 1 < n := by
  have hne : n.primeFactors ≠ ∅ := by
    intro h0
    rw [h0] at h
    simp at h
  have hnot : ¬(n = 0 ∨ n = 1) := by
    intro h01
    exact hne ((Nat.primeFactors_eq_empty).mpr h01)
  omega

/-- Three distinct prime factors force compositeness. -/
private lemma composite_of_card {n : ℕ} (h : 3 ≤ n.primeFactors.card) : n.Composite := by
  refine ⟨one_lt_of_card h, ?_⟩
  intro hp
  rw [hp.primeFactors] at h
  simp at h

/-- From p divides n, the identity (p - 1) * (n / p) + (n / p - 1) = n - 1. -/
private lemma pred_mul_div_add {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (p - 1) * (n / p) + (n / p - 1) = n - 1 := by
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
  have hm1 : 1 ≤ n / p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpdvd) hpP.pos
  have hsplit : p * (n / p) = (p - 1) * (n / p) + n / p :=
    mul_eq_pred_mul_add hpP.one_le
  have hn1 : n - 1 = p * (n / p) - 1 := by rw [hmul]
  rw [hn1, hsplit, Nat.add_sub_assoc hm1]

/-- Korselt's criterion forces an odd number: an even n would need the even
number p - 1 to divide the odd number n - 1 for some odd prime factor p. -/
private lemma odd_of_korselt {n : ℕ} (hcomp : n.Composite) (hsq : Squarefree n)
    (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) : Odd n := by
  have hn1 : 1 < n := hcomp.1
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp hodd
  have hn0 : n ≠ 0 := by omega
  have h2mem : (2 : ℕ) ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hex : ∃ p ∈ n.primeFactors, p ≠ 2 := by
    by_contra h
    push Not at h
    have hsub : n.primeFactors ⊆ {2} := fun p hp => by
      have := h p hp
      simp [this]
    have hsub' : ({2} : Finset ℕ) ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact h2mem
    have hset : n.primeFactors = {2} := Finset.Subset.antisymm hsub hsub'
    have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    rw [hset] at hprod
    simp only [Finset.prod_singleton] at hprod
    exact hcomp.2 (hprod ▸ Nat.prime_two)
  obtain ⟨p, hp, hp2⟩ := hex
  have hpprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := by
    rcases hpprime.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact Nat.odd_iff.mpr h
  have hpeven : 2 ∣ p - 1 := by
    rw [← even_iff_two_dvd]
    exact Nat.Odd.sub_odd hpodd odd_one
  have hpdvd : p - 1 ∣ n - 1 := hk p hp
  have h2n : 2 ∣ n - 1 := dvd_trans hpeven hpdvd
  have heven1 : Even (n - 1) := even_iff_two_dvd.mpr h2n
  have hnot : ¬ Even (n - 1) := by
    rw [Nat.even_sub (by omega : 1 ≤ n)]
    intro hiff
    have h1 : Even 1 := hiff.mp hodd
    rcases h1 with ⟨k, hk1⟩
    omega
  exact hnot heven1

/-- A composite squarefree number with Korselt's criterion cannot have exactly
two prime factors. -/
private lemma card_ne_two {n : ℕ} (hcomp : n.Composite) (hsq : Squarefree n) (hodd : Odd n)
    (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) : n.primeFactors.card ≠ 2 := by
  intro h
  have hn1 : 1 < n := hcomp.1
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp h
  rw [hset, Finset.prod_pair hpq] at hprod
  have hpqprod : p * q = n := hprod
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hqP : Nat.Prime q := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hpdvdn : p ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)
  have hqdvdn : q ∣ n := Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)
  have hpodd : Odd p := Odd.of_dvd_nat hodd hpdvdn
  have hqodd : Odd q := Odd.of_dvd_nat hodd hqdvdn
  have hp3 : 3 ≤ p := by
    have h2p : 2 ≤ p := hpP.two_le
    rcases hpP.eq_two_or_odd with h2 | h2
    · subst h2
      rcases hpodd with ⟨k, hk1⟩
      omega
    · omega
  have hq3 : 3 ≤ q := by
    have h2q : 2 ≤ q := hqP.two_le
    rcases hqP.eq_two_or_odd with h2 | h2
    · subst h2
      rcases hqodd with ⟨k, hk1⟩
      omega
    · omega
  have hp1 : p - 1 ∣ q - 1 := by
    have hk' := hk p (by rw [hset]; simp)
    rw [← hpqprod] at hk'
    have h1 : p - 1 ∣ p * q - 1 := hk'
    have h2 : p - 1 ∣ (p - 1) * q := dvd_mul_right _ _
    have h3 : p - 1 ∣ (p * q - 1) - (p - 1) * q := Nat.dvd_sub h1 h2
    have heq : (p * q - 1) - (p - 1) * q = q - 1 := by
      have hpq' : p * q = (p - 1) * q + q := mul_eq_pred_mul_add hpP.one_le
      have hq1 : 1 ≤ q := by omega
      rw [hpq', Nat.add_sub_assoc hq1]
      exact Nat.add_sub_cancel_left _ _
    rwa [heq] at h3
  have hq1 : q - 1 ∣ p - 1 := by
    have hk' := hk q (by rw [hset]; simp)
    rw [← hpqprod] at hk'
    have h1 : q - 1 ∣ p * q - 1 := hk'
    have h2 : q - 1 ∣ p * (q - 1) := dvd_mul_left _ _
    have h3 : q - 1 ∣ (p * q - 1) - p * (q - 1) := Nat.dvd_sub h1 h2
    have heq : (p * q - 1) - p * (q - 1) = p - 1 := by
      have hpq' : p * q = p * (q - 1) + p := mul_eq_mul_pred_add hqP.one_le
      have hp1 : 1 ≤ p := by omega
      rw [hpq', Nat.add_sub_assoc hp1]
      exact Nat.add_sub_cancel_left _ _
    rwa [heq] at h3
  have heqp : p - 1 = q - 1 := Nat.dvd_antisymm hp1 hq1
  omega

/-- A composite squarefree number with Korselt's criterion has at least three
distinct prime factors. -/
private lemma card_three_le {n : ℕ} (hcomp : n.Composite) (hsq : Squarefree n) (hodd : Odd n)
    (hk : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) : 3 ≤ n.primeFactors.card := by
  have hn1 : 1 < n := hcomp.1
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have h0 : n.primeFactors.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero.mp h] at hprod
    simp at hprod
    omega
  have h1 : n.primeFactors.card ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    rw [ha] at hprod
    simp only [Finset.prod_singleton] at hprod
    have haP : Nat.Prime a := by
      apply Nat.prime_of_mem_primeFactors
      rw [ha]
      simp
    exact hcomp.2 (hprod ▸ haP)
  have h2 : n.primeFactors.card ≠ 2 := card_ne_two hcomp hsq hodd hk
  omega

/-- Korselt plus Giuga divisibility upgrade to divisibility by p * (p - 1). -/
private lemma mul_pred_dvd {n p : ℕ} (hp : p ∈ n.primeFactors)
    (hk : (p - 1) ∣ (n - 1)) (hg : p ∣ n / p - 1) : p * (p - 1) ∣ n / p - 1 := by
  have hpP : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
  have hm1 : 1 ≤ n / p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpdvd) hpP.pos
  have h1 : (p - 1) ∣ p * (n / p) - 1 := by
    rw [hmul]
    exact hk
  have h2 : (p - 1) ∣ (p - 1) * (n / p) := dvd_mul_right _ _
  have h3 : (p - 1) ∣ (p * (n / p) - 1) - (p - 1) * (n / p) := Nat.dvd_sub h1 h2
  have heq : (p * (n / p) - 1) - (p - 1) * (n / p) = n / p - 1 := by
    have hpq' : p * (n / p) = (p - 1) * (n / p) + n / p := mul_eq_pred_mul_add hpP.one_le
    rw [hpq', Nat.add_sub_assoc hm1]
    exact Nat.add_sub_cancel_left _ _
  have hdiv : (p - 1) ∣ n / p - 1 := heq ▸ h3
  have hco : p.Coprime (p - 1) := by
    rw [Nat.coprime_self_sub_right hpP.one_le]
    exact Nat.coprime_one_right p
  exact hco.mul_dvd_of_dvd_of_dvd hg hdiv

/-- The step hypothesis is equivalent to the parent reduction's open core. -/
theorem target_iff_open_core : Target ↔ OpenCore := by
  constructor
  · intro h n hcomp hsq hk hg
    exact h n (odd_of_korselt hcomp hsq hk) hsq
      (card_three_le hcomp hsq (odd_of_korselt hcomp hsq hk) hk)
      (fun p hp => mul_pred_dvd hp (hk p hp) (hg p hp))
  · intro h n hodd hsq hcard hcomb
    refine h n (composite_of_card hcard) hsq (fun p hp => ?_) (fun p hp => ?_)
    · have hp1 : (p - 1) ∣ n / p - 1 :=
        dvd_trans (dvd_mul_left (p - 1) p) (hcomb p hp)
      have hsum : (p - 1) ∣ (p - 1) * (n / p) + (n / p - 1) :=
        dvd_add (dvd_mul_right _ _) hp1
      rwa [pred_mul_div_add hp] at hsum
    · exact dvd_trans (dvd_mul_right p (p - 1)) (hcomb p hp)

/-- The hypotheses of the step already say that n is a Carmichael number that is
also a Giuga number.  Such numbers are exactly the (unknown) counterexamples to
the Agoh-Giuga conjecture: a number that is both Giuga and Carmichael. -/
theorem carmichael_giuga_of_target_hypotheses {n : ℕ} (hsq : Squarefree n)
    (hcard : 3 ≤ n.primeFactors.card)
    (hcomb : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) :
    n.Composite ∧ Squarefree n ∧
      (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) ∧
      (∀ p ∈ n.primeFactors, p ∣ n / p - 1) := by
  refine ⟨composite_of_card hcard, hsq, ?_, ?_⟩
  · intro p hp
    have hd : (p - 1) ∣ n / p - 1 :=
      dvd_trans (dvd_mul_left (p - 1) p) (hcomb p hp)
    have hsum : (p - 1) ∣ (p - 1) * (n / p) + (n / p - 1) :=
      dvd_add (dvd_mul_right _ _) hd
    rwa [pred_mul_div_add hp] at hsum
  · intro p hp
    exact dvd_trans (dvd_mul_right p (p - 1)) (hcomb p hp)

end AgohH2

#print axioms AgohH2.target_iff_open_core
#print axioms AgohH2.carmichael_giuga_of_target_hypotheses
