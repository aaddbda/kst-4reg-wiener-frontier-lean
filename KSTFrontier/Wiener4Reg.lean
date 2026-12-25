/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic

/-!
# Wiener Index Lower Bounds and 4-Regular Certificate Soundness

This module formalizes:
1. The baseline lower bound `non_4reg_chemical_wiener_lb`: every connected non-4-regular
   chemical graph (`Δ(G) ≤ 4`) on `n ≥ 8` vertices satisfies
   `W(G) ≥ 3 * n.choose 2 - 10 * n + 7`.
2. The Moore ball-of-radius-3 bound `card_ball3_le`: under `ChemicalGraph G`, every vertex `v`
   satisfies `|{x : d(v, x) ≤ 3}| ≤ 1 + 13 * degree v`.
3. The strengthened lower bound `non_4reg_chemical_wiener_lb_strong`: every connected
   non-4-regular chemical graph on `n ≥ 41` vertices satisfies
   `W(G) ≥ 3 * n.choose 2 - 10 * n + min (n - 20) (2 * n - 73)`.
4. Parent-index BFS certificate soundness theorems `kst_conjecture2_of_parent_cert` and
   `kst_conjecture2_of_parent_cert_strong`.
-/

public section

namespace RouteC

open SimpleGraph Finset

section Definitions

variable {n : ℕ}

/-- Twice the Wiener index: sum of shortest-path distances over all ordered vertex pairs. -/
noncomputable def doubleWiener (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, G.dist u v

/-- The Wiener index `W(G) = (1/2) ∑_{u,v} d_G(u, v)`. -/
noncomputable def wienerIndex (G : SimpleGraph (Fin n)) : ℕ :=
  doubleWiener G / 2

/-- A chemical graph is a connected simple graph with maximum degree at most 4. -/
def ChemicalGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∀ v : Fin n, G.degree v ≤ 4

/-- `G` minimizes the Wiener index among all chemical graphs on `Fin n`. -/
def IsMinWiener (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    ChemicalGraph H → wienerIndex G ≤ wienerIndex H

/-- Strengthened non-4-regular defect lower bound:
    `7` for `n < 41`, and `min (n - 20) (2 * n - 73)` for `n ≥ 41`. -/
def non4DefectLB (n : ℕ) : ℕ :=
  if 41 ≤ n then min (n - 20) (2 * n - 73) else 7

/-- Twice the Wiener index is always even. -/
theorem two_mul_wienerIndex (G : SimpleGraph (Fin n)) :
    2 * wienerIndex G = doubleWiener G := by
  classical
  have heven : Even (doubleWiener G) := by
    unfold doubleWiener
    rw [← Finset.sum_product']
    have hpart : (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)) =
        ((Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2) ∪
        (((Finset.univ ×ˢ Finset.univ).filter fun p => p.2 < p.1) ∪
         ((Finset.univ ×ˢ Finset.univ).filter fun p => p.1 = p.2)) := by
      ext ⟨u, v⟩
      simp only [mem_union, mem_filter, mem_product, mem_univ, true_and, true_iff]
      exact (lt_trichotomy u v).imp_right fun h => h.symm
    rw [hpart]
    have hd1 : Disjoint
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2)
        (((Finset.univ ×ˢ Finset.univ).filter fun p => p.2 < p.1) ∪
         ((Finset.univ ×ˢ Finset.univ).filter fun p => p.1 = p.2)) := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [mem_filter, mem_union] at h1 h2
      rcases h2 with h2 | h2 <;> omega
    have hd2 : Disjoint
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1)
        ((Finset.univ ×ˢ Finset.univ).filter fun p => p.1 = p.2) := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [mem_filter] at h1 h2
      omega
    rw [sum_union hd1, sum_union hd2]
    have hdiag : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 = p.2), G.dist p.1 p.2 = 0 := by
      apply sum_eq_zero
      intro ⟨u, v⟩ hp
      simp only [mem_filter] at hp
      simp [hp.2]
    have hswap : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.2 < p.1), G.dist p.1 p.2 =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => p.1 < p.2), G.dist p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact hp
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; cases h; rfl
      · intro ⟨u, v⟩ hp
        refine ⟨(v, u), ?_, rfl⟩
        simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact hp
      · intro ⟨u, v⟩ _; exact G.dist_comm
    rw [hdiag, add_zero, hswap]
    exact ⟨_, rfl⟩
  unfold wienerIndex
  exact Nat.two_mul_div_two_of_even heven

end Definitions

section LowerBounds

variable {n : ℕ}

private lemma pair_defect_le_deg_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    let d1 := ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => G.dist p.1 p.2 = 1).card
    let d2 := ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => G.dist p.1 p.2 = 2).card
    2 * d1 + d2 ≤ ∑ v : Fin n, G.degree v * (G.degree v + 1) := by
  classical
  intro d1 d2
  have hd1 : d1 = ∑ v : Fin n, G.degree v := by
    have hbij : d1 = (univ.sigma fun u : Fin n => G.neighborFinset u).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [mem_filter, mem_product, mem_univ, true_and] at hp
        rw [mem_sigma]
        exact ⟨mem_univ u, (G.mem_neighborFinset u v).mpr (G.dist_eq_one_iff_adj.mp hp)⟩
      · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
        cases h; rfl
      · intro ⟨u, v⟩ hp
        rw [mem_sigma] at hp
        refine ⟨(u, v), ?_, rfl⟩
        simp only [mem_filter, mem_product, mem_univ, true_and]
        exact G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset u v).mp hp.2)
    rw [hbij, card_sigma]
    simp [G.card_neighborFinset_eq_degree]
  have hd2 : d2 ≤ ∑ w : Fin n, G.degree w * (G.degree w - 1) := by
    let S : Finset (Fin n × Fin n) :=
      (univ.sigma fun w : Fin n => (G.neighborFinset w).offDiag).image fun x => x.2
    have hsub : ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter
        fun p => G.dist p.1 p.2 = 2) ⊆ S := by
      intro ⟨u, v⟩ hp
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp
      obtain ⟨p, hlen⟩ := hconn.exists_walk_length_eq_dist u v
      rw [hp] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil =>
            rename_i w
            have hne : u ≠ v := by intro heq; subst heq; simp at hp
            refine mem_image.mpr ⟨⟨w, (u, v)⟩, ?_, rfl⟩
            rw [mem_sigma, mem_offDiag]
            exact ⟨mem_univ w, (G.mem_neighborFinset w u).mpr h1.symm,
              (G.mem_neighborFinset w v).mpr h2, hne⟩
          | cons _ _ => simp at hlen
    calc d2 ≤ S.card := card_le_card hsub
      _ ≤ (univ.sigma fun w : Fin n => (G.neighborFinset w).offDiag).card := card_image_le
      _ = ∑ w : Fin n, ((G.neighborFinset w).offDiag).card := card_sigma _ _
      _ = ∑ w : Fin n, G.degree w * (G.degree w - 1) := by
        apply sum_congr rfl
        intro w _
        rw [offDiag_card, G.card_neighborFinset_eq_degree, Nat.mul_sub_one]
  calc 2 * d1 + d2
      ≤ 2 * (∑ v : Fin n, G.degree v) + ∑ v : Fin n, G.degree v * (G.degree v - 1) := by
        rw [hd1]; omega
    _ = ∑ v : Fin n, (2 * G.degree v + G.degree v * (G.degree v - 1)) := by
        rw [mul_sum, ← sum_add_distrib]
    _ = ∑ v : Fin n, G.degree v * (G.degree v + 1) := by
        apply sum_congr rfl
        intro v _
        rcases Nat.eq_zero_or_pos (G.degree v) with hz | hp
        · simp [hz]
        · zify [hp]
          ring

private lemma deg_defect_sum_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ 4) :
    ∑ v : Fin n, G.degree v * (G.degree v + 1) +
      ∑ v : Fin n, (20 - G.degree v * (G.degree v + 1)) = 20 * n := by
  rw [← sum_add_distrib]
  calc ∑ v : Fin n, (G.degree v * (G.degree v + 1) + (20 - G.degree v * (G.degree v + 1)))
      = ∑ _v : Fin n, 20 := by
        apply sum_congr rfl
        intro v _
        have := hdeg v
        have hle : G.degree v * (G.degree v + 1) ≤ 20 := by nlinarith
        omega
    _ = 20 * n := by simp [mul_comm]

private lemma deg_sq_defect_ge_14 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, G.degree v ≤ 4) (hnon : ∃ v : Fin n, G.degree v < 4) :
    ∑ v : Fin n, G.degree v * (G.degree v + 1) + 14 ≤ 20 * n := by
  classical
  let gap : Fin n → ℕ := fun v => 20 - G.degree v * (G.degree v + 1)
  have hsum_eq : ∑ v : Fin n, G.degree v * (G.degree v + 1) + ∑ v : Fin n, gap v = 20 * n :=
    deg_defect_sum_eq G hdeg
  suffices hgap : 14 ≤ ∑ v : Fin n, gap v by omega
  by_cases hle2 : ∃ v : Fin n, G.degree v ≤ 2
  · obtain ⟨v0, hv0⟩ := hle2
    have h0 : 14 ≤ gap v0 := by
      dsimp [gap]
      have : G.degree v0 * (G.degree v0 + 1) ≤ 6 := by nlinarith
      omega
    have hle : gap v0 ≤ ∑ v : Fin n, gap v :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v0)
    have : 14 ≤ ∑ v : Fin n, gap v := le_trans h0 hle
    exact this
  · push Not at hle2
    have h34 : ∀ v : Fin n, G.degree v = 3 ∨ G.degree v = 4 := by
      intro v; have := hle2 v; have := hdeg v; omega
    let S3 : Finset (Fin n) := univ.filter fun v => G.degree v = 3
    have hS3_pos : 0 < S3.card := by
      obtain ⟨v0, hv0⟩ := hnon
      have h3 : G.degree v0 = 3 := by have := hle2 v0; omega
      exact Finset.card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ v0, h3⟩⟩
    have hsum_deg_eq : ∑ v : Fin n, G.degree v + S3.card = 4 * n := by
      have hpt : ∀ v : Fin n, G.degree v + (if G.degree v = 3 then 1 else 0) = 4 := by
        intro v
        rcases h34 v with h | h <;> simp [h]
      have hs := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ) fun v _ => hpt v
      simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul] at hs
      change ∑ v : Fin n, G.degree v + S3.card = n * 4 at hs
      linarith
    have heven_deg : Even (∑ v : Fin n, G.degree v) := by
      rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨#G.edgeFinset, two_mul _⟩
    have hS3_even : Even S3.card := by
      rcases heven_deg with ⟨k, hk⟩
      exact ⟨2 * n - k, by omega⟩
    have hS3_ge2 : 2 ≤ S3.card := by
      rcases hS3_even with ⟨k, hk⟩
      omega
    have hgap_ge : 8 * S3.card ≤ ∑ v : Fin n, gap v := by
      calc 8 * S3.card = ∑ _v ∈ S3, 8 := by simp [mul_comm]
        _ ≤ ∑ v ∈ S3, gap v := by
          apply sum_le_sum
          intro v hv
          simp only [S3, mem_filter] at hv
          dsimp [gap]
          rw [hv.2]
        _ ≤ ∑ v : Fin n, gap v := sum_le_sum_of_subset (subset_univ S3)
    omega

/-- Exact off-diagonal decomposition including excess over distance 3:
    `3 * n * (n - 1) + #{(u,v) | dist u v ≥ 4} ≤ doubleWiener G + 2 * d1 + d2`. -/
private lemma doubleWiener_decomp_with_far (G : SimpleGraph (Fin n)) (hconn : G.Connected) :
    let d1 := ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => G.dist p.1 p.2 = 1).card
    let d2 := ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => G.dist p.1 p.2 = 2).card
    let far :=
      ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => 4 ≤ G.dist p.1 p.2).card
    3 * n * (n - 1) + far ≤ doubleWiener G + (2 * d1 + d2) := by
  classical
  intro d1 d2 far
  let defect : Fin n × Fin n → ℕ := fun p =>
    if G.dist p.1 p.2 = 1 then 2 else if G.dist p.1 p.2 = 2 then 1 else 0
  let ex : Fin n × Fin n → ℕ := fun p =>
    if 4 ≤ G.dist p.1 p.2 then 1 else 0
  have hpair : ∀ p ∈ (univ : Finset (Fin n)).offDiag,
      3 + ex p ≤ G.dist p.1 p.2 + defect p := by
    intro ⟨u, v⟩ hp
    rw [mem_offDiag] at hp
    have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne hp.2.2
    dsimp [defect, ex]
    split_ifs <;> omega
  have hc : (univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
    rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hoff_le : 3 * n * (n - 1) +
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, ex p ≤
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, (G.dist p.1 p.2 + defect p) := by
    have h1 := sum_le_sum hpair
    rw [sum_add_distrib] at h1
    calc 3 * n * (n - 1) + ∑ p ∈ (univ : Finset (Fin n)).offDiag, ex p
        = ∑ _p ∈ (univ : Finset (Fin n)).offDiag, 3 +
          ∑ p ∈ (univ : Finset (Fin n)).offDiag, ex p := by
            simp only [sum_const, hc, smul_eq_mul]; ring
      _ ≤ ∑ p ∈ (univ : Finset (Fin n)).offDiag, (G.dist p.1 p.2 + defect p) := h1
  have hsub_off :
      (univ : Finset (Fin n)).offDiag ⊆ (univ ×ˢ univ : Finset (Fin n × Fin n)) := by
    intro ⟨u, v⟩ _; simp
  have hex_eq : ∑ p ∈ (univ : Finset (Fin n)).offDiag, ex p = far := by
    calc ∑ p ∈ (univ : Finset (Fin n)).offDiag, ex p
        = ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)), ex p := by
          apply sum_subset hsub_off
          intro ⟨u, v⟩ _ hnot
          have heq : u = v := by
            by_contra hne
            exact hnot (mem_offDiag.mpr ⟨mem_univ u, mem_univ v, hne⟩)
          rw [heq]
          simp [ex]
      _ = far := by
          simp [ex, far]
  have hfull_le : 3 * n * (n - 1) + far ≤
      ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)), (G.dist p.1 p.2 + defect p) := by
    rw [← hex_eq]
    exact le_trans hoff_le (sum_le_sum_of_subset hsub_off)
  have hsum_def : ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)), defect p = 2 * d1 + d2 := by
    have heq : ∀ p : Fin n × Fin n, defect p =
        (if G.dist p.1 p.2 = 1 then 2 else 0) + (if G.dist p.1 p.2 = 2 then 1 else 0) := by
      intro p; dsimp [defect]; split_ifs <;> omega
    calc ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)), defect p
        = ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)),
            ((if G.dist p.1 p.2 = 1 then 2 else 0) + (if G.dist p.1 p.2 = 2 then 1 else 0)) :=
          sum_congr rfl fun p _ => heq p
      _ = ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)),
            (if G.dist p.1 p.2 = 1 then 2 else 0) +
          ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)),
            (if G.dist p.1 p.2 = 2 then 1 else 0) :=
          sum_add_distrib
      _ = 2 * d1 + d2 := by
          simp [d1, d2, sum_ite, mul_comm]
  rw [sum_add_distrib, hsum_def] at hfull_le
  have hdw_eq : ∑ p ∈ (univ ×ˢ univ : Finset (Fin n × Fin n)), G.dist p.1 p.2 =
      doubleWiener G := by
    unfold doubleWiener
    exact Finset.sum_product' univ univ (fun u v => G.dist u v)
  rw [hdw_eq] at hfull_le
  exact hfull_le

/-- Moore ball-of-radius-3 bound in any chemical graph (`Δ(G) ≤ 4`):
    every vertex `v` reaches at most `1 + 13 * degree v` vertices within distance 3. -/
theorem card_ball3_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (v : Fin n) :
    (Finset.univ.filter fun x : Fin n => G.dist v x ≤ 3).card ≤ 1 + 13 * G.degree v := by
  classical
  let S0 : Finset (Fin n) := {v}
  let S1 : Finset (Fin n) := univ.filter fun x => G.dist v x = 1
  let S2 : Finset (Fin n) := univ.filter fun x => G.dist v x = 2
  let S3 : Finset (Fin n) := univ.filter fun x => G.dist v x = 3
  have hcover :
      (univ.filter fun x : Fin n => G.dist v x ≤ 3) ⊆ S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [S0, S1, S2, S3, mem_union, mem_singleton, mem_filter, mem_univ, true_and]
    rcases (show G.dist v x = 0 ∨ G.dist v x = 1 ∨ G.dist v x = 2 ∨ G.dist v x = 3 by omega)
      with h0 | h1 | h2 | h3
    · left; exact (hG.1.dist_eq_zero_iff.mp h0).symm
    · right; left; exact h1
    · right; right; left; exact h2
    · right; right; right; exact h3
  have hS0 : S0.card = 1 := card_singleton v
  have hS1 : S1.card = G.degree v := by
    have heq : S1 = G.neighborFinset v := by
      ext x
      simp only [S1, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      exact G.dist_eq_one_iff_adj
    rw [heq, G.card_neighborFinset_eq_degree]
  have hS2 : S2.card ≤ 3 * S1.card := by
    have hsub : S2 ⊆ S1.biUnion fun u => (G.neighborFinset u).erase v := by
      intro x hx
      simp only [S2, mem_filter, mem_univ, true_and] at hx
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist v x
      rw [hx] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil =>
            rename_i u
            refine mem_biUnion.mpr ⟨u, ?_, ?_⟩
            · simp only [S1, mem_filter, mem_univ, true_and]
              exact G.dist_eq_one_iff_adj.mpr h1
            · rw [mem_erase, SimpleGraph.mem_neighborFinset]
              refine ⟨fun hxv => ?_, h2⟩
              subst hxv; simp at hx
          | cons _ _ => simp at hlen
    calc S2.card ≤ (S1.biUnion fun u => (G.neighborFinset u).erase v).card := card_le_card hsub
      _ ≤ ∑ u ∈ S1, ((G.neighborFinset u).erase v).card := card_biUnion_le
      _ ≤ ∑ _u ∈ S1, 3 := by
        apply sum_le_sum
        intro u hu
        simp only [S1, mem_filter, mem_univ, true_and] at hu
        have hmem : v ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u v).mpr (G.dist_eq_one_iff_adj.mp hu).symm
        rw [card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
        have := hG.2 u; omega
      _ = 3 * S1.card := by simp [mul_comm]
  have hS3 : S3.card ≤ 3 * S2.card := by
    have hsub : S3 ⊆ S2.biUnion fun u => (G.neighborFinset u).filter fun x => G.dist v x = 3 := by
      intro x hx
      simp only [S3, mem_filter, mem_univ, true_and] at hx
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist v x
      rw [hx] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil => simp at hlen
          | cons h3 s =>
            cases s with
            | nil =>
              rename_i w u
              have hdu_le : G.dist v u ≤ 2 :=
                G.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
              have hdu_ge : 2 ≤ G.dist v u := by
                have := h3.diff_dist_adj (u := v)
                omega
              have hdu : G.dist v u = 2 := by omega
              refine mem_biUnion.mpr ⟨u, ?_, ?_⟩
              · simp only [S2, mem_filter, mem_univ, true_and]; exact hdu
              · simp only [mem_filter, SimpleGraph.mem_neighborFinset]
                exact ⟨h3, hx⟩
            | cons _ _ => simp at hlen
    calc S3.card ≤ (S2.biUnion fun u => (G.neighborFinset u).filter fun x => G.dist v x = 3).card
          := card_le_card hsub
      _ ≤ ∑ u ∈ S2, ((G.neighborFinset u).filter fun x => G.dist v x = 3).card :=
          card_biUnion_le
      _ ≤ ∑ _u ∈ S2, 3 := by
        apply sum_le_sum
        intro u hu
        simp only [S2, mem_filter, mem_univ, true_and] at hu
        obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist v u
        rw [hu] at hlen
        cases p with
        | nil => simp at hlen
        | cons h1 q =>
          cases q with
          | nil => simp at hlen
          | cons h2 r =>
            cases r with
            | nil =>
              rename_i w
              have hw_mem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr h2.symm
              have hw_dist : G.dist v w = 1 := G.dist_eq_one_iff_adj.mpr h1
              have hsub_er : ((G.neighborFinset u).filter fun x => G.dist v x = 3) ⊆
                  (G.neighborFinset u).erase w := by
                intro x hx
                simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
                rw [mem_erase, SimpleGraph.mem_neighborFinset]
                refine ⟨fun hxw => ?_, hx.1⟩
                subst hxw; omega
              calc ((G.neighborFinset u).filter fun x => G.dist v x = 3).card
                  ≤ ((G.neighborFinset u).erase w).card := card_le_card hsub_er
                _ = G.degree u - 1 := by
                    rw [card_erase_of_mem hw_mem, G.card_neighborFinset_eq_degree]
                _ ≤ 3 := by have := hG.2 u; omega
            | cons _ _ => simp at hlen
      _ = 3 * S2.card := by simp [mul_comm]
  calc (univ.filter fun x : Fin n => G.dist v x ≤ 3).card
      ≤ (S0 ∪ (S1 ∪ (S2 ∪ S3))).card := card_le_card hcover
    _ ≤ S0.card + (S1.card + (S2.card + S3.card)) := by
        grw [card_union_le, card_union_le, card_union_le]
    _ ≤ 1 + 13 * G.degree v := by omega

/-- Number of vertices at distance ≥ 4 from `v` is at least `n - (1 + 13 * degree v)`. -/
private lemma card_far_from_ge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (v : Fin n) :
    n - (1 + 13 * G.degree v) ≤ (Finset.univ.filter fun x : Fin n => 4 ≤ G.dist v x).card := by
  classical
  have hpart : (univ.filter fun x : Fin n => G.dist v x ≤ 3).card +
      (univ.filter fun x : Fin n => 4 ≤ G.dist v x).card = n := by
    have hcomp : (univ.filter fun x : Fin n => 4 ≤ G.dist v x) =
        (univ.filter fun x : Fin n => ¬ G.dist v x ≤ 3) := by
      ext x; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hcomp, Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hb := card_ball3_le G hG v
  omega

/-- Helper: bound `|B_3(w)|` when `w` is adjacent to a vertex `u` with `degree u ≤ du`. -/
private lemma card_ball3_adj_le_helper (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) {u w : Fin n} (hadj : G.Adj u w) {du dw : ℕ}
    (hdu : G.degree u ≤ du) (hdw : G.degree w ≤ dw) (hdu_pos : 1 ≤ du) (hdw_pos : 1 ≤ dw) :
    (Finset.univ.filter fun x : Fin n => G.dist w x ≤ 3).card ≤
      1 + dw + 4 * ((du - 1) + 3 * (dw - 1)) := by
  classical
  let S0 : Finset (Fin n) := {w}
  let S1 : Finset (Fin n) := univ.filter fun x => G.dist w x = 1
  let S2 : Finset (Fin n) := univ.filter fun x => G.dist w x = 2
  let S3 : Finset (Fin n) := univ.filter fun x => G.dist w x = 3
  have hcover :
      (univ.filter fun x : Fin n => G.dist w x ≤ 3) ⊆ S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [S0, S1, S2, S3, mem_union, mem_singleton, mem_filter, mem_univ, true_and]
    rcases (show G.dist w x = 0 ∨ G.dist w x = 1 ∨ G.dist w x = 2 ∨ G.dist w x = 3 by omega)
      with h0 | h1 | h2 | h3
    · left; exact (hG.1.dist_eq_zero_iff.mp h0).symm
    · right; left; exact h1
    · right; right; left; exact h2
    · right; right; right; exact h3
  have hS0 : S0.card = 1 := card_singleton w
  have hS1_eq : S1 = G.neighborFinset w := by
    ext x
    simp only [S1, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    exact G.dist_eq_one_iff_adj
  have hS1 : S1.card = G.degree w := by rw [hS1_eq, G.card_neighborFinset_eq_degree]
  have hu_mem : u ∈ S1 := by rw [hS1_eq, SimpleGraph.mem_neighborFinset]; exact hadj.symm
  have hS2 : S2.card ≤ (du - 1) + 3 * (dw - 1) := by
    have hsub : S2 ⊆ S1.biUnion fun z => (G.neighborFinset z).erase w := by
      intro x hx
      simp only [S2, mem_filter, mem_univ, true_and] at hx
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist w x
      rw [hx] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil =>
            rename_i z
            refine mem_biUnion.mpr ⟨z, ?_, ?_⟩
            · simp only [S1, mem_filter, mem_univ, true_and]
              exact G.dist_eq_one_iff_adj.mpr h1
            · rw [mem_erase, SimpleGraph.mem_neighborFinset]
              refine ⟨fun hxw => ?_, h2⟩
              subst hxw; simp at hx
          | cons _ _ => simp at hlen
    have hstep_z : ∀ z ∈ S1, ((G.neighborFinset z).erase w).card ≤
        if z = u then du - 1 else 3 := by
      intro z hz
      simp only [S1, mem_filter, mem_univ, true_and] at hz
      have hmem : w ∈ G.neighborFinset z :=
        (G.mem_neighborFinset z w).mpr (G.dist_eq_one_iff_adj.mp hz).symm
      rw [card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
      split_ifs with hzu
      · subst hzu; omega
      · have := hG.2 z; omega
    calc S2.card ≤ (S1.biUnion fun z => (G.neighborFinset z).erase w).card := card_le_card hsub
      _ ≤ ∑ z ∈ S1, ((G.neighborFinset z).erase w).card := card_biUnion_le
      _ ≤ ∑ z ∈ S1, (if z = u then du - 1 else 3) := sum_le_sum hstep_z
      _ = (du - 1) + ∑ _z ∈ S1.erase u, 3 := by
          rw [← Finset.add_sum_erase S1 _ hu_mem, ite_eq_left_iff.mpr fun h => absurd rfl h]
          congr 1
          apply sum_congr rfl
          intro z hz
          exact ite_eq_right_iff.mpr fun h => absurd h (mem_erase.mp hz).1
      _ = (du - 1) + 3 * (S1.card - 1) := by
          simp [card_erase_of_mem hu_mem, mul_comm]
      _ ≤ (du - 1) + 3 * (dw - 1) := by omega
  have hS3 : S3.card ≤ 3 * S2.card := by
    have hsub : S3 ⊆ S2.biUnion fun z => (G.neighborFinset z).filter fun x => G.dist w x = 3 := by
      intro x hx
      simp only [S3, mem_filter, mem_univ, true_and] at hx
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist w x
      rw [hx] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil => simp at hlen
          | cons h3 s =>
            cases s with
            | nil =>
              rename_i y z
              have hdz_le : G.dist w z ≤ 2 :=
                G.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
              have hdz_ge : 2 ≤ G.dist w z := by
                have := h3.diff_dist_adj (u := w)
                omega
              refine mem_biUnion.mpr ⟨z, ?_, ?_⟩
              · simp only [S2, mem_filter, mem_univ, true_and]; omega
              · simp only [mem_filter, SimpleGraph.mem_neighborFinset]
                exact ⟨h3, hx⟩
            | cons _ _ => simp at hlen
    calc S3.card ≤ (S2.biUnion fun z => (G.neighborFinset z).filter fun x => G.dist w x = 3).card
          := card_le_card hsub
      _ ≤ ∑ z ∈ S2, ((G.neighborFinset z).filter fun x => G.dist w x = 3).card :=
          card_biUnion_le
      _ ≤ ∑ _z ∈ S2, 3 := by
        apply sum_le_sum
        intro z hz
        simp only [S2, mem_filter, mem_univ, true_and] at hz
        obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist w z
        rw [hz] at hlen
        cases p with
        | nil => simp at hlen
        | cons h1 q =>
          cases q with
          | nil => simp at hlen
          | cons h2 r =>
            cases r with
            | nil =>
              rename_i y
              have hy_mem : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr h2.symm
              have hy_dist : G.dist w y = 1 := G.dist_eq_one_iff_adj.mpr h1
              have hsub_er : ((G.neighborFinset z).filter fun x => G.dist w x = 3) ⊆
                  (G.neighborFinset z).erase y := by
                intro x hx
                simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
                rw [mem_erase, SimpleGraph.mem_neighborFinset]
                refine ⟨fun hxy => ?_, hx.1⟩
                subst hxy; omega
              calc ((G.neighborFinset z).filter fun x => G.dist w x = 3).card
                  ≤ ((G.neighborFinset z).erase y).card := card_le_card hsub_er
                _ = G.degree z - 1 := by
                    rw [card_erase_of_mem hy_mem, G.card_neighborFinset_eq_degree]
                _ ≤ 3 := by have := hG.2 z; omega
            | cons _ _ => simp at hlen
      _ = 3 * S2.card := by simp [mul_comm]
  calc (univ.filter fun x : Fin n => G.dist w x ≤ 3).card
      ≤ (S0 ∪ (S1 ∪ (S2 ∪ S3))).card := card_le_card hcover
    _ ≤ S0.card + (S1.card + (S2.card + S3.card)) := by
        grw [card_union_le, card_union_le, card_union_le]
    _ ≤ 1 + dw + 4 * ((du - 1) + 3 * (dw - 1)) := by omega

/-- Any neighbor `w` of a vertex `u` with `degree u ≤ 3` has `|B_3(w)| ≤ 49`. -/
theorem card_ball3_adj_deg3_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) {u w : Fin n} (hadj : G.Adj u w) (hdu : G.degree u ≤ 3) :
    (Finset.univ.filter fun x : Fin n => G.dist w x ≤ 3).card ≤ 49 := by
  have := card_ball3_adj_le_helper G hG hadj hdu (hG.2 w) (by omega) (by omega)
  omega

/-- Any neighbor `w` of a vertex `u` with `degree u ≤ 2` has `|B_3(w)| ≤ 45`. -/
theorem card_ball3_adj_deg2_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) {u w : Fin n} (hadj : G.Adj u w) (hdu : G.degree u ≤ 2) :
    (Finset.univ.filter fun x : Fin n => G.dist w x ≤ 3).card ≤ 45 := by
  have := card_ball3_adj_le_helper G hG hadj hdu (hG.2 w) (by omega) (by omega)
  omega

/-- A degree-3 vertex `w` adjacent to another degree-3 vertex `u` has `|B_3(w)| ≤ 36`. -/
theorem card_ball3_deg3_adj_deg3_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) {u w : Fin n} (hadj : G.Adj u w)
    (hdu : G.degree u = 3) (hdw : G.degree w = 3) :
    (Finset.univ.filter fun x : Fin n => G.dist w x ≤ 3).card ≤ 36 := by
  have := card_ball3_adj_le_helper G hG hadj (le_of_eq hdu) (le_of_eq hdw) (by omega) (by omega)
  omega

private lemma card_far_of_ball3_le (G : SimpleGraph (Fin n))
    {v : Fin n} {b : ℕ}
    (hb : (Finset.univ.filter fun x : Fin n => G.dist v x ≤ 3).card ≤ b) :
    n - b ≤ (Finset.univ.filter fun x : Fin n => 4 ≤ G.dist v x).card := by
  classical
  have hpart : (univ.filter fun x : Fin n => G.dist v x ≤ 3).card +
      (univ.filter fun x : Fin n => 4 ≤ G.dist v x).card = n := by
    have hcomp : (univ.filter fun x : Fin n => 4 ≤ G.dist v x) =
        (univ.filter fun x : Fin n => ¬ G.dist v x ≤ 3) := by
      ext x; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hcomp, Finset.card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  omega

/-- Baseline universal lower bound: every non-4-regular chemical graph on `n ≥ 8` vertices has
    Wiener index at least `3 * n.choose 2 - 10 * n + 7`. -/
theorem non_4reg_chemical_wiener_lb (hn : 8 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (hnon : ∃ v : Fin n, G.degree v < 4) :
    3 * n.choose 2 - 10 * n + 7 ≤ wienerIndex G := by
  have hdef := doubleWiener_decomp_with_far G hG.1
  have hdeg_bd := pair_defect_le_deg_sum G hG.1
  have hsq_bd := deg_sq_defect_ge_14 G hG.2 hnon
  have h2W := two_mul_wienerIndex G
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h3choose : 3 * n * (n - 1) = 6 * n.choose 2 := by linarith
  have hmul : 7 * n ≤ n * (n - 1) := by
    have : 7 ≤ n - 1 := by omega
    nlinarith
  have hn_pos : 10 * n ≤ 3 * n.choose 2 := by omega
  omega

/-- Strengthened Moore lower bound: every non-4-regular chemical graph on `n ≥ 41` vertices has
    Wiener index at least `3 * n.choose 2 - 10 * n + min (n - 20) (2 * n - 73)`. -/
theorem non_4reg_chemical_wiener_lb_strong (hn : 41 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (hnon : ∃ v : Fin n, G.degree v < 4) :
    3 * n.choose 2 - 10 * n + min (n - 20) (2 * n - 73) ≤ wienerIndex G := by
  classical
  have hdef := doubleWiener_decomp_with_far G hG.1
  have hdeg_bd := pair_defect_le_deg_sum G hG.1
  have h2W := two_mul_wienerIndex G
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h3choose : 3 * n * (n - 1) = 6 * n.choose 2 := by linarith
  have hmul : 7 * n ≤ n * (n - 1) := by
    have : 7 ≤ n - 1 := by omega
    nlinarith
  have hn_pos : 10 * n ≤ 3 * n.choose 2 := by omega
  let farPairs : Finset (Fin n × Fin n) :=
    (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => 4 ≤ G.dist p.1 p.2
  have hcomb : 2 * min (n - 20) (2 * n - 73) ≤
      (20 * n - ∑ v : Fin n, G.degree v * (G.degree v + 1)) + farPairs.card := by
    let gap : Fin n → ℕ := fun v => 20 - G.degree v * (G.degree v + 1)
    have hsum_eq := deg_defect_sum_eq G hG.2
    have hsub_gap :
        20 * n - ∑ v : Fin n, G.degree v * (G.degree v + 1) = ∑ v : Fin n, gap v := by
      dsimp [gap]; omega
    rw [hsub_gap]
    by_cases hle2 : ∃ v : Fin n, G.degree v ≤ 2
    · -- Case A: some vertex v0 has degree ≤ 2
      obtain ⟨v0, hv0⟩ := hle2
      have hgap_ge : 14 ≤ ∑ v : Fin n, gap v := by
        have h0 : 14 ≤ gap v0 := by
          dsimp [gap]
          have : G.degree v0 * (G.degree v0 + 1) ≤ 6 := by nlinarith
          omega
        exact le_trans h0 (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v0))
      let F0 : Finset (Fin n) := univ.filter fun x => 4 ≤ G.dist v0 x
      have hF0 : n - 27 ≤ F0.card := by
        have hf := card_far_from_ge G hG v0
        have : 1 + 13 * G.degree v0 ≤ 27 := by omega
        exact le_trans (by omega) hf
      let L : Finset (Fin n × Fin n) := F0.image fun x => (v0, x)
      let R : Finset (Fin n × Fin n) := F0.image fun x => (x, v0)
      have hLcard : L.card = F0.card :=
        card_image_of_injective F0 (fun a b h => (Prod.mk.inj h).2)
      have hRcard : R.card = F0.card :=
        card_image_of_injective F0 (fun a b h => (Prod.mk.inj h).1)
      have hdisj : Disjoint L R := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ hL hR
        obtain ⟨x, hx, heq1⟩ := mem_image.mp hL
        obtain ⟨y, _, heq2⟩ := mem_image.mp hR
        have ha : v0 = a := (Prod.mk.inj heq1).1
        have hb : x = b := (Prod.mk.inj heq1).2
        have hb2 : v0 = b := (Prod.mk.inj heq2).2
        simp only [F0, mem_filter, mem_univ, true_and] at hx
        have hxv : x = v0 := hb.trans hb2.symm
        subst hxv; simp at hx
      have hsub : L ∪ R ⊆ farPairs := by
        intro ⟨a, b⟩ h
        rcases mem_union.mp h with hL | hR
        · obtain ⟨x, hx, heq⟩ := mem_image.mp hL
          have : (v0, x) = (a, b) := heq
          cases this
          simp only [F0, farPairs, mem_filter, mem_product, mem_univ, true_and] at hx ⊢
          exact hx
        · obtain ⟨x, hx, heq⟩ := mem_image.mp hR
          have : (x, v0) = (a, b) := heq
          cases this
          simp only [F0, farPairs, mem_filter, mem_product, mem_univ, true_and] at hx ⊢
          rw [G.dist_comm]; exact hx
      have hfar_ge : 2 * (n - 27) ≤ farPairs.card := by
        calc 2 * (n - 27) ≤ L.card + R.card := by rw [hLcard, hRcard]; omega
          _ = (L ∪ R).card := (card_union_of_disjoint hdisj).symm
          _ ≤ farPairs.card := card_le_card hsub
      have hmin_le : min (n - 20) (2 * n - 73) ≤ n - 20 := min_le_left _ _
      omega
    · -- Case B: all vertices have degree 3 or 4
      push Not at hle2
      have h34 : ∀ v : Fin n, G.degree v = 3 ∨ G.degree v = 4 := by
        intro v; have := hle2 v; have := hG.2 v; omega
      let S3 : Finset (Fin n) := univ.filter fun v => G.degree v = 3
      have hS3_pos : 0 < S3.card := by
        obtain ⟨v0, hv0⟩ := hnon
        have h3 : G.degree v0 = 3 := by have := hle2 v0; omega
        exact Finset.card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ v0, h3⟩⟩
      have hsum_deg_eq : ∑ v : Fin n, G.degree v + S3.card = 4 * n := by
        have hpt : ∀ v : Fin n, G.degree v + (if G.degree v = 3 then 1 else 0) = 4 := by
          intro v; rcases h34 v with h | h <;> simp [h]
        have hs := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ) fun v _ => hpt v
        simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul] at hs
        change ∑ v : Fin n, G.degree v + S3.card = n * 4 at hs
        linarith
      have heven_deg : Even (∑ v : Fin n, G.degree v) := by
        rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨#G.edgeFinset, two_mul _⟩
      have hS3_even : Even S3.card := by
        rcases heven_deg with ⟨k, hk⟩; exact ⟨2 * n - k, by omega⟩
      have hS3_ge2 : 2 ≤ S3.card := by rcases hS3_even with ⟨k, hk⟩; omega
      have hgap_ge : 8 * S3.card ≤ ∑ v : Fin n, gap v := by
        calc 8 * S3.card = ∑ _v ∈ S3, 8 := by simp [mul_comm]
          _ ≤ ∑ v ∈ S3, gap v := by
            apply sum_le_sum; intro v hv
            simp only [S3, mem_filter] at hv; dsimp [gap]; rw [hv.2]
          _ ≤ ∑ v : Fin n, gap v := sum_le_sum_of_subset (subset_univ S3)
      let A : Finset (Fin n × Fin n) := farPairs.filter fun p => p.1 ∈ S3
      let B : Finset (Fin n × Fin n) := farPairs.filter fun p => p.2 ∈ S3
      have hA_ge : S3.card * (n - 40) ≤ A.card := by
        have hpart :
            A.card = ∑ u ∈ S3, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
          have hbij : A.card = (S3.sigma fun u : Fin n =>
              univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
            refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
            · intro ⟨u, x⟩ hp
              simp only [A, farPairs, mem_filter, mem_product, mem_univ, true_and] at hp
              rw [mem_sigma]; exact ⟨hp.2, mem_filter.mpr ⟨mem_univ x, hp.1⟩⟩
            · intro ⟨u1, x1⟩ _ ⟨u2, x2⟩ _ h; cases h; rfl
            · intro ⟨u, x⟩ hp
              rw [mem_sigma] at hp
              have hx := (mem_filter.mp hp.2).2
              refine ⟨(u, x), ?_, rfl⟩
              simp only [A, farPairs, mem_filter, mem_product, mem_univ, true_and]
              exact ⟨hx, hp.1⟩
          rw [hbij, card_sigma]
        rw [hpart]
        calc S3.card * (n - 40) = ∑ _u ∈ S3, (n - 40) := by simp
          _ ≤ ∑ u ∈ S3, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
            apply sum_le_sum; intro u hu
            have hdu : G.degree u = 3 := (mem_filter.mp hu).2
            have hf := card_far_from_ge G hG u
            rw [hdu] at hf; omega
      have hB_eq : B.card = A.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          simp only [A, B, farPairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
          rw [G.dist_comm]; exact hp
        · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; cases h; rfl
        · intro ⟨u, v⟩ hp
          refine ⟨(v, u), ?_, rfl⟩
          simp only [A, B, farPairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
          rw [G.dist_comm]; exact hp
      by_cases ht2 : S3.card = 2
      · have hinter : (A ∩ B).card ≤ 2 := by
          have hsub : A ∩ B ⊆ S3.offDiag := by
            intro ⟨u, v⟩ hp
            simp only [mem_inter, A, B, farPairs, mem_filter, mem_product, mem_univ, true_and] at hp
            rw [mem_offDiag]
            refine ⟨hp.1.2, hp.2.2, fun h => ?_⟩
            change u = v at h
            rw [h] at hp; simp at hp
          calc (A ∩ B).card ≤ S3.offDiag.card := card_le_card hsub
            _ = S3.card * (S3.card - 1) := by rw [offDiag_card, Nat.mul_sub_one]
            _ = 2 := by rw [ht2]
        have hunion_le : (A ∪ B).card ≤ farPairs.card := by
          apply card_le_card
          intro p hp
          rcases mem_union.mp hp with hA | hB
          · exact (mem_filter.mp hA).1
          · exact (mem_filter.mp hB).1
        have hinc : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
          card_union_add_card_inter A B
        have hA2 : 2 * (n - 40) ≤ A.card := by rw [ht2] at hA_ge; exact hA_ge
        have hgap2 : 16 ≤ ∑ v : Fin n, gap v := by rw [ht2] at hgap_ge; omega
        have hmin_le : min (n - 20) (2 * n - 73) ≤ 2 * n - 73 := min_le_right _ _
        omega
      · have ht4 : 4 ≤ S3.card := by rcases hS3_even with ⟨k, hk⟩; omega
        have hA_le : A.card ≤ farPairs.card := card_le_card (filter_subset _ _)
        have hA4 : 4 * (n - 40) ≤ A.card := le_trans (Nat.mul_le_mul_right _ ht4) hA_ge
        have hgap4 : 32 ≤ ∑ v : Fin n, gap v := by omega
        have hmin_le : min (n - 20) (2 * n - 73) ≤ 2 * n - 73 := min_le_right _ _
        omega
  have hsq_le : ∑ v : Fin n, G.degree v * (G.degree v + 1) ≤ 20 * n := by
    have := deg_defect_sum_eq G hG.2; omega
  change 2 * min (n - 20) (2 * n - 73) ≤
      (20 * n - ∑ v : Fin n, G.degree v * (G.degree v + 1)) +
      ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter
        fun p => 4 ≤ G.dist p.1 p.2).card at hcomb
  omega

/-- In a minimizer the vertices of degree less than four form a clique. -/
theorem adjacent_of_deficient (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (hmin : IsMinWiener G) {u v : Fin n}
    (hne : u ≠ v) (hu : G.degree u < 4) (hv : G.degree v < 4) : G.Adj u v := by
  classical
  by_contra hno
  let H := G ⊔ SimpleGraph.edge u v
  have hle : G ≤ H := le_sup_left
  have hH : ChemicalGraph H := by
    refine ⟨hG.1.mono hle, ?_⟩
    intro x
    rw [← H.card_neighborFinset_eq_degree]
    by_cases hxu : x = u
    · subst x
      have hi : H.neighborFinset u ⊆ insert v (G.neighborFinset u) := by
        intro y hy
        simp only [H, mem_neighborFinset, sup_adj, edge_adj, mem_insert] at hy ⊢
        grind
      have h := (card_le_card hi).trans (card_insert_le _ _)
      rw [G.card_neighborFinset_eq_degree] at h
      omega
    by_cases hxv : x = v
    · subst x
      have hi : H.neighborFinset v ⊆ insert u (G.neighborFinset v) := by
        intro y hy
        simp only [H, mem_neighborFinset, sup_adj, edge_adj, mem_insert] at hy ⊢
        grind
      have h := (card_le_card hi).trans (card_insert_le _ _)
      rw [G.card_neighborFinset_eq_degree] at h
      omega
    have hi : H.neighborFinset x ⊆ G.neighborFinset x := by
      intro y hy
      simp only [H, mem_neighborFinset, sup_adj, edge_adj] at hy ⊢
      grind
    exact (card_le_card hi).trans (by rw [G.card_neighborFinset_eq_degree]; exact hG.2 x)
  have hdist : ∀ x y, H.dist x y ≤ G.dist x y := fun x y => (hG.1 x y).dist_anti hle
  have hlt : H.dist u v < G.dist u v := by
    have h : H.Adj u v := Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
    rw [H.dist_eq_one_iff_adj.mpr h]
    exact hG.1.one_lt_dist_of_ne_of_not_adj hne hno
  have hsum : doubleWiener H < doubleWiener G := by
    unfold doubleWiener
    apply Finset.sum_lt_sum (fun x _ => sum_le_sum fun y _ => hdist x y)
    exact ⟨u, mem_univ _, sum_lt_sum (fun y _ => hdist u y) ⟨v, mem_univ _, hlt⟩⟩
  have := hmin H hH
  rw [← two_mul_wienerIndex, ← two_mul_wienerIndex] at hsum
  omega

/-- Gain for a nonregular minimizer, counting both neighbors at degree two. -/
@[expose]
def minDefect (n : ℕ) : ℕ := if 46 ≤ n then 2 * n - 64 else 2 * n - 65

private theorem wiener_lb_cases (hn : 43 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (hnon : ∃ v : Fin n, G.degree v < 4)
    (tgt : ℕ) (hcap : tgt ≤ minDefect n)
    (hcase : IsMinWiener G ∨ tgt ≤ 5 * n - 223) :
    3 * n.choose 2 - 10 * n + tgt ≤ wienerIndex G := by
  classical
  have hdef := doubleWiener_decomp_with_far G hG.1
  have hdeg_bd := pair_defect_le_deg_sum G hG.1
  have h2W := two_mul_wienerIndex G
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h3choose : 3 * n * (n - 1) = 6 * n.choose 2 := by linarith
  have hmul : 7 * n ≤ n * (n - 1) := by
    have : 7 ≤ n - 1 := by omega
    nlinarith
  have hn_pos : 10 * n ≤ 3 * n.choose 2 := by omega
  let farPairs : Finset (Fin n × Fin n) :=
    (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => 4 ≤ G.dist p.1 p.2
  have hU_far : ∀ (U : Finset (Fin n)),
      (farPairs.filter fun p => p.1 ∈ U).card =
        ∑ u ∈ U, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
    intro U
    have hbij : (farPairs.filter fun p => p.1 ∈ U).card =
        (U.sigma fun u : Fin n => univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨u, x⟩ hp
        simp only [farPairs, mem_filter, mem_product, mem_univ, true_and] at hp
        rw [mem_sigma]; exact ⟨hp.2, mem_filter.mpr ⟨mem_univ x, hp.1⟩⟩
      · intro ⟨u1, x1⟩ _ ⟨u2, x2⟩ _ h; cases h; rfl
      · intro ⟨u, x⟩ hp
        rw [mem_sigma] at hp
        have hx := (mem_filter.mp hp.2).2
        refine ⟨(u, x), ?_, rfl⟩
        simp only [farPairs, mem_filter, mem_product, mem_univ, true_and]
        exact ⟨hx, hp.1⟩
    rw [hbij, card_sigma]
  have hU_symm : ∀ (U : Finset (Fin n)),
      (farPairs.filter fun p => p.2 ∈ U).card = (farPairs.filter fun p => p.1 ∈ U).card := by
    intro U
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [farPairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      rw [G.dist_comm]; exact hp
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; cases h; rfl
    · intro ⟨u, v⟩ hp
      refine ⟨(v, u), ?_, rfl⟩
      simp only [farPairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      rw [G.dist_comm]; exact hp
  have hU_union : ∀ (U : Finset (Fin n)),
      ((farPairs.filter fun p => p.1 ∈ U) ∪ (farPairs.filter fun p => p.2 ∈ U)).card ≤
        farPairs.card := by
    intro U; apply card_le_card; intro p hp
    rcases mem_union.mp hp with h1 | h2
    · exact (mem_filter.mp h1).1
    · exact (mem_filter.mp h2).1
  let gap : Fin n → ℕ := fun v => 20 - G.degree v * (G.degree v + 1)
  have hsum_eq := deg_defect_sum_eq G hG.2
  have hsub_gap :
      20 * n - ∑ v : Fin n, G.degree v * (G.degree v + 1) = ∑ v : Fin n, gap v := by
    dsimp [gap]; omega
  unfold minDefect at hcap
  have hcomb : 2 * tgt ≤ (∑ v : Fin n, gap v) + farPairs.card := by
    by_cases hle2 : ∃ v : Fin n, G.degree v ≤ 2
    · obtain ⟨v0, hv0⟩ := hle2
      have hgap_ge : 14 ≤ ∑ v : Fin n, gap v := by
        have h0 : 14 ≤ gap v0 := by
          dsimp [gap]
          have : G.degree v0 * (G.degree v0 + 1) ≤ 6 := by nlinarith
          omega
        exact le_trans h0 (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v0))
      let N := G.neighborFinset v0
      let U := insert v0 N
      let A := farPairs.filter fun p => p.1 ∈ U
      let B := farPairs.filter fun p => p.2 ∈ U
      have hN : N.card = G.degree v0 := G.card_neighborFinset_eq_degree _
      have hvN : v0 ∉ N := by simp [N]
      have hA : n - (1 + 13 * G.degree v0) + G.degree v0 * (n - 45) ≤ A.card := by
        have hb : G.degree v0 * (n - 45) ≤
            ∑ u ∈ N, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
          calc G.degree v0 * (n - 45) = ∑ _u ∈ N, (n - 45) := by simp [hN]
            _ ≤ _ := by
              apply sum_le_sum
              intro u hu
              have hadj := (G.mem_neighborFinset v0 u).mp hu
              exact card_far_of_ball3_le G (card_ball3_adj_deg2_le G hG hadj hv0)
        have heq := hU_far U
        rw [show U = insert v0 N from rfl, sum_insert hvN] at heq
        change A.card = _ at heq
        rw [heq]
        exact Nat.add_le_add (card_far_from_ge G hG v0) hb
      have hnear : ∀ u ∈ U, G.dist v0 u ≤ 1 := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · simp
        · exact (G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v0 u).mp hu)).le
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ ha hb
        simp only [A, B, farPairs, mem_filter, mem_product, mem_univ, true_and] at ha hb
        have htri : G.dist a b ≤ G.dist a v0 + G.dist v0 b := hG.1.dist_triangle
        have has : G.dist a v0 = G.dist v0 a := G.dist_comm
        rw [has] at htri
        have := hnear a ha.2
        have := hnear b hb.2
        omega
      have hAB : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hdisj
      have hB : B.card = A.card := hU_symm U
      have hu : (A ∪ B).card ≤ farPairs.card := hU_union U
      let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hpos := hG.1.preconnected.degree_pos_of_nontrivial v0
      interval_cases G.degree v0 <;> split at hcap <;> omega
    · push Not at hle2
      have h34 : ∀ v : Fin n, G.degree v = 3 ∨ G.degree v = 4 := by
        intro v; have := hle2 v; have := hG.2 v; omega
      let S3 : Finset (Fin n) := univ.filter fun v => G.degree v = 3
      have hS3_pos : 0 < S3.card := by
        obtain ⟨v0, hv0⟩ := hnon
        have h3 : G.degree v0 = 3 := by have := hle2 v0; omega
        exact Finset.card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ v0, h3⟩⟩
      have hsum_deg_eq : ∑ v : Fin n, G.degree v + S3.card = 4 * n := by
        have hpt : ∀ v : Fin n, G.degree v + (if G.degree v = 3 then 1 else 0) = 4 := by
          intro v; rcases h34 v with h | h <;> simp [h]
        have hs := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ) fun v _ => hpt v
        simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul] at hs
        change ∑ v : Fin n, G.degree v + S3.card = n * 4 at hs
        linarith
      have heven_deg : Even (∑ v : Fin n, G.degree v) := by
        rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨#G.edgeFinset, two_mul _⟩
      have hS3_even : Even S3.card := by
        rcases heven_deg with ⟨k, hk⟩; exact ⟨2 * n - k, by omega⟩
      have hS3_ge2 : 2 ≤ S3.card := by rcases hS3_even with ⟨k, hk⟩; omega
      have hgap_ge : 8 * S3.card ≤ ∑ v : Fin n, gap v := by
        calc 8 * S3.card = ∑ _v ∈ S3, 8 := by simp [mul_comm]
          _ ≤ ∑ v ∈ S3, gap v := by
            apply sum_le_sum; intro v hv
            simp only [S3, mem_filter] at hv; dsimp [gap]; rw [hv.2]
          _ ≤ ∑ v : Fin n, gap v := sum_le_sum_of_subset (subset_univ S3)
      by_cases ht2 : S3.card = 2
      · obtain ⟨u1, u2, h12, hS3_eq⟩ := Finset.card_eq_two.mp ht2
        have hd1 : G.degree u1 = 3 :=
          (mem_filter.mp (show u1 ∈ S3 by rw [hS3_eq]; simp)).2
        have hd2 : G.degree u2 = 3 :=
          (mem_filter.mp (show u2 ∈ S3 by rw [hS3_eq]; simp)).2
        have hgap2 : 16 ≤ ∑ v : Fin n, gap v := by rw [ht2] at hgap_ge; omega
        by_cases hadj12 : G.Adj u1 u2
        · let U : Finset (Fin n) := {u1, u2}
          let A := farPairs.filter fun p => p.1 ∈ U
          let B := farPairs.filter fun p => p.2 ∈ U
          have hA_ge : 2 * (n - 36) ≤ A.card := by
            have heq := hU_far U
            have hs : ∑ u ∈ U, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card =
                (univ.filter fun x : Fin n => 4 ≤ G.dist u1 x).card +
                (univ.filter fun x : Fin n => 4 ≤ G.dist u2 x).card := by
              simp [U, Finset.sum_pair h12]
            have hf1 := card_far_of_ball3_le G (card_ball3_deg3_adj_deg3_le G hG hadj12 hd1 hd2)
            have hf2 :=
              card_far_of_ball3_le G (card_ball3_deg3_adj_deg3_le G hG hadj12.symm hd2 hd1)
            change A.card = _ at heq
            rw [hs] at heq
            omega
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro ⟨a, b⟩ hA hB
            simp only [A, B, U, farPairs, mem_filter, mem_product, mem_univ, true_and,
              mem_insert, mem_singleton] at hA hB
            rcases hA.2 with ha | ha <;> rcases hB.2 with hb | hb
            · subst ha; subst hb; simp at hA
            · subst ha; subst hb; have := G.dist_eq_one_iff_adj.mpr hadj12; omega
            · subst ha; subst hb; have := G.dist_eq_one_iff_adj.mpr hadj12.symm; omega
            · subst ha; subst hb; simp at hA
          have hfar_ge : 4 * (n - 36) ≤ farPairs.card := by
            have hAB : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hdisj
            have hB : B.card = A.card := hU_symm U
            have hu : (A ∪ B).card ≤ farPairs.card := hU_union U
            omega
          have htgt : tgt ≤ 2 * n - 64 := by split at hcap <;> omega
          omega
        · let N1 := G.neighborFinset u1
          have hN1_card : N1.card = 3 := by rw [G.card_neighborFinset_eq_degree, hd1]
          have hdisj_S3N1 : Disjoint S3 N1 := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            rw [hS3_eq, mem_insert, mem_singleton] at h1
            have hadjx := (G.mem_neighborFinset u1 x).mp h2
            rcases h1 with hx | hx
            · subst hx; exact hadjx.ne rfl
            · subst hx; exact hadj12 hadjx
          let U : Finset (Fin n) := S3 ∪ N1
          have hU_card : U.card = 5 := by
            rw [card_union_of_disjoint hdisj_S3N1, ht2, hN1_card]
          let A := farPairs.filter fun p => p.1 ∈ U
          let B := farPairs.filter fun p => p.2 ∈ U
          have hA_ge : 2 * (n - 40) + 3 * (n - 49) ≤ A.card := by
            have heq := hU_far U
            rw [sum_union hdisj_S3N1] at heq
            have hsS3 : 2 * (n - 40) ≤
                ∑ u ∈ S3, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
              calc 2 * (n - 40) = ∑ _u ∈ S3, (n - 40) := by simp [ht2]
                _ ≤ ∑ u ∈ S3, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
                    apply sum_le_sum; intro u hu
                    have hdu : G.degree u = 3 := (mem_filter.mp hu).2
                    have hf := card_far_from_ge G hG u
                    rw [hdu] at hf; omega
            have hsN1 : 3 * (n - 49) ≤
                ∑ w ∈ N1, (univ.filter fun x : Fin n => 4 ≤ G.dist w x).card := by
              calc 3 * (n - 49) = ∑ _w ∈ N1, (n - 49) := by simp [hN1_card]
                _ ≤ ∑ w ∈ N1, (univ.filter fun x : Fin n => 4 ≤ G.dist w x).card := by
                    apply sum_le_sum; intro w hw
                    have hadjw : G.Adj u1 w := (G.mem_neighborFinset u1 w).mp hw
                    exact card_far_of_ball3_le G
                      (card_ball3_adj_deg3_le G hG hadjw (le_of_eq hd1))
            change A.card = _ at heq
            omega
          have hinter : (A ∩ B).card ≤ 8 := by
            let Ue := U.erase u2
            have hu2U : u2 ∈ U := mem_union_left N1 (hS3_eq ▸ mem_insert_of_mem
              (mem_singleton_self u2))
            have hUe_card : Ue.card = 4 := by rw [card_erase_of_mem hu2U, hU_card]
            let L := Ue.image fun x => (u2, x)
            let R := Ue.image fun x => (x, u2)
            have hsub : A ∩ B ⊆ L ∪ R := by
              intro ⟨a, b⟩ hp
              simp only [mem_inter, A, B, farPairs, mem_filter, mem_product, mem_univ,
                true_and] at hp
              have hne : a ≠ b := fun h => by subst h; simp at hp
              by_cases ha2 : a = u2
              · subst ha2
                exact mem_union_left R
                  (mem_image.mpr ⟨b, mem_erase.mpr ⟨hne.symm, hp.2.2⟩, rfl⟩)
              · by_cases hb2 : b = u2
                · subst hb2
                  exact mem_union_right L
                    (mem_image.mpr ⟨a, mem_erase.mpr ⟨ha2, hp.1.2⟩, rfl⟩)
                · exfalso
                  have hmem_core : ∀ z ∈ U, z ≠ u2 → z = u1 ∨ G.Adj u1 z := by
                    intro z hz hzne
                    rcases mem_union.mp hz with hzS | hzN
                    · rw [hS3_eq, mem_insert, mem_singleton] at hzS
                      rcases hzS with h1 | h2
                      · left; exact h1
                      · exact absurd h2 hzne
                    · right; exact (G.mem_neighborFinset u1 z).mp hzN
                  have htri : G.dist a b ≤ 2 := by
                    rcases hmem_core a hp.1.2 ha2 with rfl | h1 <;>
                      rcases hmem_core b hp.2.2 hb2 with rfl | h2
                    · simp
                    · have := G.dist_eq_one_iff_adj.mpr h2; omega
                    · have := G.dist_eq_one_iff_adj.mpr h1.symm; omega
                    · exact le_trans (G.dist_le (Walk.cons h1.symm (Walk.cons h2 Walk.nil)))
                        (by simp)
                  omega
            calc (A ∩ B).card ≤ (L ∪ R).card := card_le_card hsub
              _ ≤ L.card + R.card := card_union_le L R
              _ ≤ Ue.card + Ue.card := add_le_add card_image_le card_image_le
              _ = 8 := by rw [hUe_card]
          have hfar_ge : 2 * (2 * (n - 40) + 3 * (n - 49)) - 8 ≤ farPairs.card := by
            have hinc : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
              card_union_add_card_inter A B
            have hB : B.card = A.card := hU_symm U
            have hu : (A ∪ B).card ≤ farPairs.card := hU_union U
            omega
          have htgt : tgt ≤ 5 * n - 223 := by
            rcases hcase with hmin | hsmall
            · exact (hadj12 (adjacent_of_deficient G hG hmin h12 (by omega) (by omega))).elim
            · exact hsmall
          omega
      · have ht4 : 4 ≤ S3.card := by rcases hS3_even with ⟨k, hk⟩; omega
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ht4
        let A := farPairs.filter fun p => p.1 ∈ T
        let B := farPairs.filter fun p => p.2 ∈ T
        have hA_ge : 4 * (n - 40) ≤ A.card := by
          have heq := hU_far T
          calc 4 * (n - 40) = ∑ _u ∈ T, (n - 40) := by simp [hTcard]
            _ ≤ ∑ u ∈ T, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
                apply sum_le_sum; intro u hu
                have hdu : G.degree u = 3 := (mem_filter.mp (hTsub hu)).2
                have hf := card_far_from_ge G hG u
                rw [hdu] at hf; omega
            _ = A.card := heq.symm
        have hinter : (A ∩ B).card ≤ 12 := by
          have hsub : A ∩ B ⊆ T.offDiag := by
            intro ⟨u, v⟩ hp
            simp only [mem_inter, A, B, farPairs, mem_filter, mem_product, mem_univ,
              true_and] at hp
            rw [mem_offDiag]
            refine ⟨hp.1.2, hp.2.2, fun h => ?_⟩
            change u = v at h
            rw [h] at hp; simp at hp
          calc (A ∩ B).card ≤ T.offDiag.card := card_le_card hsub
            _ = T.card * (T.card - 1) := by rw [offDiag_card, Nat.mul_sub_one]
            _ = 12 := by rw [hTcard]
        have hfar_ge : 8 * (n - 40) - 12 ≤ farPairs.card := by
          have hinc : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
            card_union_add_card_inter A B
          have hB : B.card = A.card := hU_symm T
          have hu : (A ∪ B).card ≤ farPairs.card := hU_union T
          omega
        have hgap4 : 32 ≤ ∑ v : Fin n, gap v := by omega
        have htgt : tgt ≤ 4 * n - 150 := by split at hcap <;> omega
        omega
  rw [← hsub_gap] at hcomb
  change 2 * tgt ≤
      (20 * n - ∑ v : Fin n, G.degree v * (G.degree v + 1)) +
      ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter
        fun p => 4 ≤ G.dist p.1 p.2).card at hcomb
  omega

/-- The earlier unconditional neighbor bound is retained. -/
theorem non_4reg_chemical_wiener_lb_neighbor (hn : 50 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (hnon : ∃ v : Fin n, G.degree v < 4) :
    3 * n.choose 2 - 10 * n +
      min (2 * n - 65) (min (5 * n - 223) (4 * n - 150)) ≤ wienerIndex G :=
  wiener_lb_cases (by omega) G hG hnon _ (by unfold minDefect; split <;> omega)
    (Or.inr ((min_le_right _ _).trans (min_le_left _ _)))

/-- Saturation rules out two nonadjacent degree-three vertices at a minimum. -/
theorem non_4reg_min_wiener_lb (hn : 43 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (hmin : IsMinWiener G) (hnon : ∃ v : Fin n, G.degree v < 4) :
    3 * n.choose 2 - 10 * n + minDefect n ≤ wienerIndex G :=
  wiener_lb_cases hn G hG hnon _ le_rfl (Or.inl hmin)

/-- Any neighbor `w` of a degree-1 vertex `u` has `|B_3(w)| ≤ 41`. -/
theorem card_ball3_adj_deg1_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) {u w : Fin n} (hadj : G.Adj u w) (hdu : G.degree u = 1) :
    (Finset.univ.filter fun x : Fin n => G.dist w x ≤ 3).card ≤ 41 := by
  have := card_ball3_adj_le_helper G hG hadj (le_of_eq hdu) (hG.2 w) (by omega) (by omega)
  omega

/-- A degree-3 vertex `u` adjacent to a degree-3 vertex `v` in a triangle has `|B_3(u)| ≤ 28`. -/
theorem card_ball3_deg3_adj_deg3_triangle_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) {u v z : Fin n} (huv : G.Adj u v) (huz : G.Adj u z) (hvz : G.Adj v z)
    (hdu : G.degree u = 3) (hdv : G.degree v = 3) :
    (Finset.univ.filter fun x : Fin n => G.dist u x ≤ 3).card ≤ 28 := by
  classical
  let S0 : Finset (Fin n) := {u}
  let S1 : Finset (Fin n) := univ.filter fun x => G.dist u x = 1
  let S2 : Finset (Fin n) := univ.filter fun x => G.dist u x = 2
  let S3 : Finset (Fin n) := univ.filter fun x => G.dist u x = 3
  have hcover : (univ.filter fun x : Fin n => G.dist u x ≤ 3) ⊆
      S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [S0, S1, S2, S3, mem_union, mem_singleton, mem_filter, mem_univ, true_and]
    rcases (show G.dist u x = 0 ∨ G.dist u x = 1 ∨ G.dist u x = 2 ∨ G.dist u x = 3 by omega)
      with h0 | h1 | h2 | h3
    · left; exact (hG.1.dist_eq_zero_iff.mp h0).symm
    · right; left; exact h1
    · right; right; left; exact h2
    · right; right; right; exact h3
  have hS0 : S0.card = 1 := card_singleton u
  have hS1_eq : S1 = G.neighborFinset u := by
    ext x; simp only [S1, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    exact G.dist_eq_one_iff_adj
  have hS1 : S1.card = 3 := by rw [hS1_eq, G.card_neighborFinset_eq_degree, hdu]
  have hv_mem : v ∈ S1 := by rw [hS1_eq, SimpleGraph.mem_neighborFinset]; exact huv
  have hz_mem : z ∈ S1 := by rw [hS1_eq, SimpleGraph.mem_neighborFinset]; exact huz
  have hvz_ne : v ≠ z := hvz.ne
  have hS2 : S2.card ≤ 6 := by
    have hsub : S2 ⊆ S1.biUnion fun w => (G.neighborFinset w).filter fun x => G.dist u x = 2 := by
      intro x hx
      simp only [S2, mem_filter, mem_univ, true_and] at hx
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist u x
      rw [hx] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil =>
            rename_i w
            refine mem_biUnion.mpr ⟨w, ?_, ?_⟩
            · simp only [S1, mem_filter, mem_univ, true_and]
              exact G.dist_eq_one_iff_adj.mpr h1
            · simp only [mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨h2, hx⟩
          | cons _ _ => simp at hlen
    have hcard_w : ∀ w ∈ S1, ((G.neighborFinset w).filter fun x => G.dist u x = 2).card ≤
        if w = v then 1 else if w = z then 2 else 3 := by
      intro w hw
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (hS1_eq ▸ hw)
      have hu_nb : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr huw.symm
      have hdu0 : G.dist u u = 0 := G.dist_self
      split_ifs with hwv hwz
      · subst hwv
        have hz_nb : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr hvz
        have hsub2 : ((G.neighborFinset w).filter fun x => G.dist u x = 2) ⊆
            ((G.neighborFinset w).erase u).erase z := by
          intro x hx
          simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
          rw [mem_erase, mem_erase, SimpleGraph.mem_neighborFinset]
          refine ⟨fun h => by subst h; have := G.dist_eq_one_iff_adj.mpr huz; omega,
            fun h => by subst h; omega, hx.1⟩
        have hz_in_er : z ∈ (G.neighborFinset w).erase u :=
          mem_erase.mpr ⟨huz.ne.symm, hz_nb⟩
        calc ((G.neighborFinset w).filter fun x => G.dist u x = 2).card
            ≤ (((G.neighborFinset w).erase u).erase z).card := card_le_card hsub2
          _ = G.degree w - 2 := by
              rw [card_erase_of_mem hz_in_er, card_erase_of_mem hu_nb,
                G.card_neighborFinset_eq_degree]; omega
          _ = 1 := by omega
      · subst hwz
        have hv_nb : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvz.symm
        have hsub2 : ((G.neighborFinset w).filter fun x => G.dist u x = 2) ⊆
            ((G.neighborFinset w).erase u).erase v := by
          intro x hx
          simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
          rw [mem_erase, mem_erase, SimpleGraph.mem_neighborFinset]
          refine ⟨fun h => by subst h; have := G.dist_eq_one_iff_adj.mpr huv; omega,
            fun h => by subst h; omega, hx.1⟩
        have hv_in_er : v ∈ (G.neighborFinset w).erase u :=
          mem_erase.mpr ⟨huv.ne.symm, hv_nb⟩
        calc ((G.neighborFinset w).filter fun x => G.dist u x = 2).card
            ≤ (((G.neighborFinset w).erase u).erase v).card := card_le_card hsub2
          _ = G.degree w - 2 := by
              rw [card_erase_of_mem hv_in_er, card_erase_of_mem hu_nb,
                G.card_neighborFinset_eq_degree]; omega
          _ ≤ 2 := by have := hG.2 w; omega
      · have hsub2 : ((G.neighborFinset w).filter fun x => G.dist u x = 2) ⊆
            (G.neighborFinset w).erase u := by
          intro x hx
          simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
          rw [mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => by subst h; omega, hx.1⟩
        calc ((G.neighborFinset w).filter fun x => G.dist u x = 2).card
            ≤ ((G.neighborFinset w).erase u).card := card_le_card hsub2
          _ = G.degree w - 1 := by
              rw [card_erase_of_mem hu_nb, G.card_neighborFinset_eq_degree]
          _ ≤ 3 := by have := hG.2 w; omega
    have hz_in_erv : z ∈ S1.erase v := mem_erase.mpr ⟨hvz_ne.symm, hz_mem⟩
    have hrest_card : ((S1.erase v).erase z).card = 1 := by
      rw [card_erase_of_mem hz_in_erv, card_erase_of_mem hv_mem, hS1]
    calc S2.card ≤ (S1.biUnion fun w => (G.neighborFinset w).filter fun x => G.dist u x = 2).card
          := card_le_card hsub
      _ ≤ ∑ w ∈ S1, ((G.neighborFinset w).filter fun x => G.dist u x = 2).card :=
          card_biUnion_le
      _ ≤ ∑ w ∈ S1, (if w = v then 1 else if w = z then 2 else 3) := sum_le_sum hcard_w
      _ = 1 + ∑ w ∈ S1.erase v, (if w = v then 1 else if w = z then 2 else 3) := by
          rw [← Finset.add_sum_erase S1 _ hv_mem]; simp
      _ = 1 + (2 + ∑ w ∈ (S1.erase v).erase z,
            (if w = v then 1 else if w = z then 2 else 3)) := by
          rw [← Finset.add_sum_erase (S1.erase v) _ hz_in_erv]
          simp [hvz_ne.symm]
      _ = 6 := by
          have hsum1 : ∑ w ∈ (S1.erase v).erase z,
              (if w = v then 1 else if w = z then 2 else 3) = 3 := by
            calc _ = ∑ _w ∈ (S1.erase v).erase z, 3 := by
                  apply sum_congr rfl; intro w hw
                  have h1 : w ≠ z := (mem_erase.mp hw).1
                  have h2 : w ≠ v := (mem_erase.mp (mem_erase.mp hw).2).1
                  simp [h1, h2]
              _ = 3 := by simp [hrest_card]
          omega
  have hS3 : S3.card ≤ 3 * S2.card := by
    have hsub : S3 ⊆ S2.biUnion fun w => (G.neighborFinset w).filter fun x => G.dist u x = 3 := by
      intro x hx
      simp only [S3, mem_filter, mem_univ, true_and] at hx
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist u x
      rw [hx] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil => simp at hlen
          | cons h3 s =>
            cases s with
            | nil =>
              rename_i y w
              have hdw_le : G.dist u w ≤ 2 := G.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
              have hdw_ge : 2 ≤ G.dist u w := by have := h3.diff_dist_adj (u := u); omega
              refine mem_biUnion.mpr ⟨w, ?_, ?_⟩
              · simp only [S2, mem_filter, mem_univ, true_and]; omega
              · simp only [mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨h3, hx⟩
            | cons _ _ => simp at hlen
    calc S3.card ≤ (S2.biUnion fun w => (G.neighborFinset w).filter fun x => G.dist u x = 3).card
          := card_le_card hsub
      _ ≤ ∑ w ∈ S2, ((G.neighborFinset w).filter fun x => G.dist u x = 3).card :=
          card_biUnion_le
      _ ≤ ∑ _w ∈ S2, 3 := by
        apply sum_le_sum; intro w hw
        simp only [S2, mem_filter, mem_univ, true_and] at hw
        obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist u w
        rw [hw] at hlen
        cases p with
        | nil => simp at hlen
        | cons h1 q =>
          cases q with
          | nil => simp at hlen
          | cons h2 r =>
            cases r with
            | nil =>
              rename_i y
              have hy_mem : y ∈ G.neighborFinset w := (G.mem_neighborFinset w y).mpr h2.symm
              have hy_dist : G.dist u y = 1 := G.dist_eq_one_iff_adj.mpr h1
              have hsub_er : ((G.neighborFinset w).filter fun x => G.dist u x = 3) ⊆
                  (G.neighborFinset w).erase y := by
                intro x hx
                simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
                rw [mem_erase, SimpleGraph.mem_neighborFinset]
                exact ⟨fun hxy => by subst hxy; omega, hx.1⟩
              calc ((G.neighborFinset w).filter fun x => G.dist u x = 3).card
                  ≤ ((G.neighborFinset w).erase y).card := card_le_card hsub_er
                _ = G.degree w - 1 := by
                    rw [card_erase_of_mem hy_mem, G.card_neighborFinset_eq_degree]
                _ ≤ 3 := by have := hG.2 w; omega
            | cons _ _ => simp at hlen
      _ = 3 * S2.card := by simp [mul_comm]
  calc (univ.filter fun x : Fin n => G.dist u x ≤ 3).card
      ≤ (S0 ∪ (S1 ∪ (S2 ∪ S3))).card := card_le_card hcover
    _ ≤ S0.card + (S1.card + (S2.card + S3.card)) := by
        grw [card_union_le, card_union_le, card_union_le]
    _ ≤ 28 := by omega

/-- A neighbor `w` of `u1` where `u1 ~ u2`, `deg u1 = deg u2 = 3`, `w ≠ u2`, `¬u2 ~ w`
    satisfies `|B_3(w)| ≤ 48`. -/
theorem card_ball3_adj_deg3_adj_deg3_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) {u1 u2 w : Fin n}
    (h12 : G.Adj u1 u2) (h1w : G.Adj u1 w) (hne : w ≠ u2) (hna : ¬G.Adj u2 w)
    (hd1 : G.degree u1 = 3) (hd2 : G.degree u2 = 3) :
    (Finset.univ.filter fun x : Fin n => G.dist w x ≤ 3).card ≤ 48 := by
  classical
  let S0 : Finset (Fin n) := {w}
  let S1 : Finset (Fin n) := univ.filter fun x => G.dist w x = 1
  let S2 : Finset (Fin n) := univ.filter fun x => G.dist w x = 2
  let S3 : Finset (Fin n) := univ.filter fun x => G.dist w x = 3
  have hcover : (univ.filter fun x : Fin n => G.dist w x ≤ 3) ⊆
      S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [S0, S1, S2, S3, mem_union, mem_singleton, mem_filter, mem_univ, true_and]
    rcases (show G.dist w x = 0 ∨ G.dist w x = 1 ∨ G.dist w x = 2 ∨ G.dist w x = 3 by omega)
      with h0 | h1 | h2 | h3
    · left; exact (hG.1.dist_eq_zero_iff.mp h0).symm
    · right; left; exact h1
    · right; right; left; exact h2
    · right; right; right; exact h3
  have hS0 : S0.card = 1 := card_singleton w
  have hS1_eq : S1 = G.neighborFinset w := by
    ext x; simp only [S1, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    exact G.dist_eq_one_iff_adj
  have hS1 : S1.card = G.degree w := by rw [hS1_eq, G.card_neighborFinset_eq_degree]
  have hu1_mem : u1 ∈ S1 := by rw [hS1_eq, SimpleGraph.mem_neighborFinset]; exact h1w.symm
  have hS2 : S2.card ≤ 11 := by
    have hsub : S2 ⊆ S1.biUnion fun z => (G.neighborFinset z).erase w := by
      intro x hx
      simp only [S2, mem_filter, mem_univ, true_and] at hx
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist w x
      rw [hx] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil =>
            rename_i z
            refine mem_biUnion.mpr ⟨z, ?_, ?_⟩
            · simp only [S1, mem_filter, mem_univ, true_and]
              exact G.dist_eq_one_iff_adj.mpr h1
            · rw [mem_erase, SimpleGraph.mem_neighborFinset]
              exact ⟨fun hxw => by subst hxw; simp at hx, h2⟩
          | cons _ _ => simp at hlen
    have hstep_z : ∀ z ∈ S1,
        ((G.neighborFinset z).erase w).card ≤ if z = u1 then 2 else 3 := by
      intro z hz
      simp only [S1, mem_filter, mem_univ, true_and] at hz
      have hmem : w ∈ G.neighborFinset z :=
        (G.mem_neighborFinset z w).mpr (G.dist_eq_one_iff_adj.mp hz).symm
      rw [card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
      split_ifs with hzu
      · subst hzu; omega
      · have := hG.2 z; omega
    calc S2.card ≤ (S1.biUnion fun z => (G.neighborFinset z).erase w).card := card_le_card hsub
      _ ≤ ∑ z ∈ S1, ((G.neighborFinset z).erase w).card := card_biUnion_le
      _ ≤ ∑ z ∈ S1, (if z = u1 then 2 else 3) := sum_le_sum hstep_z
      _ = 2 + ∑ _z ∈ S1.erase u1, 3 := by
          rw [← Finset.add_sum_erase S1 _ hu1_mem]; simp only [ite_true]
          congr 1; apply sum_congr rfl; intro z hz
          exact ite_eq_right_iff.mpr fun h => absurd h (mem_erase.mp hz).1
      _ = 2 + 3 * (S1.card - 1) := by simp [card_erase_of_mem hu1_mem, mul_comm]
      _ ≤ 11 := by have := hG.2 w; omega
  have hu2_S2 : u2 ∈ S2 := by
    simp only [S2, mem_filter, mem_univ, true_and]
    have hle : G.dist w u2 ≤ 2 := G.dist_le (Walk.cons h1w.symm (Walk.cons h12 Walk.nil))
    have hgt : 1 < G.dist w u2 := hG.1.one_lt_dist_of_ne_of_not_adj hne fun h => hna h.symm
    omega
  have hS3 : S3.card ≤ 32 := by
    have hsub : S3 ⊆ S2.biUnion fun z => (G.neighborFinset z).filter fun x => G.dist w x = 3 := by
      intro x hx
      simp only [S3, mem_filter, mem_univ, true_and] at hx
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist w x
      rw [hx] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil => simp at hlen
          | cons h3 s =>
            cases s with
            | nil =>
              rename_i y z
              have hdz_le : G.dist w z ≤ 2 := G.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
              have hdz_ge : 2 ≤ G.dist w z := by have := h3.diff_dist_adj (u := w); omega
              refine mem_biUnion.mpr ⟨z, ?_, ?_⟩
              · simp only [S2, mem_filter, mem_univ, true_and]; omega
              · simp only [mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨h3, hx⟩
            | cons _ _ => simp at hlen
    have hstep_z : ∀ z ∈ S2, ((G.neighborFinset z).filter fun x => G.dist w x = 3).card ≤
        if z = u2 then 2 else 3 := by
      intro z hz
      simp only [S2, mem_filter, mem_univ, true_and] at hz
      obtain ⟨p, hlen⟩ := hG.1.exists_walk_length_eq_dist w z
      rw [hz] at hlen
      cases p with
      | nil => simp at hlen
      | cons h1 q =>
        cases q with
        | nil => simp at hlen
        | cons h2 r =>
          cases r with
          | nil =>
            rename_i y
            have hy_mem : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr h2.symm
            have hy_dist : G.dist w y = 1 := G.dist_eq_one_iff_adj.mpr h1
            have hsub_er : ((G.neighborFinset z).filter fun x => G.dist w x = 3) ⊆
                (G.neighborFinset z).erase y := by
              intro x hx
              simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hx
              rw [mem_erase, SimpleGraph.mem_neighborFinset]
              exact ⟨fun hxy => by subst hxy; omega, hx.1⟩
            calc ((G.neighborFinset z).filter fun x => G.dist w x = 3).card
                ≤ ((G.neighborFinset z).erase y).card := card_le_card hsub_er
              _ = G.degree z - 1 := by
                  rw [card_erase_of_mem hy_mem, G.card_neighborFinset_eq_degree]
              _ ≤ if z = u2 then 2 else 3 := by
                  split_ifs with hzu
                  · subst hzu; omega
                  · have := hG.2 z; omega
          | cons _ _ => simp at hlen
    calc S3.card ≤ (S2.biUnion fun z => (G.neighborFinset z).filter fun x => G.dist w x = 3).card
          := card_le_card hsub
      _ ≤ ∑ z ∈ S2, ((G.neighborFinset z).filter fun x => G.dist w x = 3).card :=
          card_biUnion_le
      _ ≤ ∑ z ∈ S2, (if z = u2 then 2 else 3) := sum_le_sum hstep_z
      _ = 2 + ∑ _z ∈ S2.erase u2, 3 := by
          rw [← Finset.add_sum_erase S2 _ hu2_S2]; simp only [ite_true]
          congr 1; apply sum_congr rfl; intro z hz
          exact ite_eq_right_iff.mpr fun h => absurd h (mem_erase.mp hz).1
      _ = 2 + 3 * (S2.card - 1) := by simp [card_erase_of_mem hu2_S2, mul_comm]
      _ ≤ 32 := by omega
  calc (univ.filter fun x : Fin n => G.dist w x ≤ 3).card
      ≤ (S0 ∪ (S1 ∪ (S2 ∪ S3))).card := card_le_card hcover
    _ ≤ S0.card + (S1.card + (S2.card + S3.card)) := by
        grw [card_union_le, card_union_le, card_union_le]
    _ ≤ 48 := by have := hG.2 w; omega

/-- In a connected minimum-Wiener chemical graph on `n ≥ 5` vertices with minimum degree ≥ 3,
    there cannot be 4 or more degree-3 vertices (they would form a disconnected `K_4`). -/
theorem deficient_clique_no_four_deg3 (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (hmin : IsMinWiener G) (hge3 : ∀ v : Fin n, 3 ≤ G.degree v) :
    (Finset.univ.filter fun v : Fin n => G.degree v = 3).card ≤ 2 := by
  classical
  let S3 : Finset (Fin n) := univ.filter fun v => G.degree v = 3
  have h34 : ∀ v : Fin n, G.degree v = 3 ∨ G.degree v = 4 := by
    intro v; have := hge3 v; have := hG.2 v; omega
  have hsum_deg_eq : ∑ v : Fin n, G.degree v + S3.card = 4 * n := by
    have hpt : ∀ v : Fin n, G.degree v + (if G.degree v = 3 then 1 else 0) = 4 := by
      intro v; rcases h34 v with h | h <;> simp [h]
    have hs := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ) fun v _ => hpt v
    simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at hs
    change ∑ v : Fin n, G.degree v + S3.card = n * 4 at hs
    linarith
  have heven_deg : Even (∑ v : Fin n, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨#G.edgeFinset, two_mul _⟩
  have hS3_even : Even S3.card := by
    rcases heven_deg with ⟨k, hk⟩; exact ⟨2 * n - k, by omega⟩
  by_contra hgt
  have hge4 : 4 ≤ S3.card := by
    rcases hS3_even with ⟨k, hk⟩
    have hgt' : 2 < S3.card := Nat.lt_of_not_ge hgt
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge4
  have hclosed : ∀ u ∈ T, ∀ w : Fin n, G.Adj u w → w ∈ T := by
    intro u hu w huw
    have hdu : G.degree u = 3 := (mem_filter.mp (hTsub hu)).2
    have hT_er_sub : T.erase u ⊆ G.neighborFinset u := by
      intro z hz
      have hzu : z ≠ u := (mem_erase.mp hz).1
      have hdz : G.degree z = 3 := (mem_filter.mp (hTsub (mem_erase.mp hz).2)).2
      exact (G.mem_neighborFinset u z).mpr
        (adjacent_of_deficient G hG hmin hzu.symm (by omega) (by omega))
    have hcard_eq : (T.erase u).card = (G.neighborFinset u).card := by
      rw [card_erase_of_mem hu, hTcard, G.card_neighborFinset_eq_degree, hdu]
    have hEq := Finset.eq_of_subset_of_card_le hT_er_sub (le_of_eq hcard_eq.symm)
    have hw_er : w ∈ T.erase u := hEq ▸ (G.mem_neighborFinset u w).mpr huw
    exact (mem_erase.mp hw_er).2
  have hwalk_closed : ∀ {u w : Fin n}, G.Walk u w → u ∈ T → w ∈ T := by
    intro u w p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro hu; exact ih (hclosed _ hu _ hadj)
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0⟩ := hTne
  have hall : ∀ w : Fin n, w ∈ T := fun w => by
    obtain ⟨p⟩ := hG.1.preconnected u0 w
    exact hwalk_closed p hu0
  have hTeq : T = univ := Finset.eq_univ_iff_forall.mpr hall
  have := hTcard; rw [hTeq, card_univ, Fintype.card_fin] at this; omega

/-- Strengthened v3.0.0 minimizer-specific defect lower bound.
    Values: `43..45 → 21, 23, 25`; `46..48 → 28, 30, 32`; `49 → 37`; `50 → 40`. -/
@[expose]
def minDefectV3 (n : ℕ) : ℕ :=
  if 49 ≤ n then min (2 * n - 48) (3 * n - 110)
  else if 46 ≤ n then 2 * n - 64
  else 2 * n - 65

/-- Strengthened v3.0.0 lower bound for a putative non-4-regular minimum-Wiener chemical graph.
    Applies ONLY to minimizers `IsMinWiener G`, not arbitrary non-4-regular chemical graphs. -/
theorem non_4reg_min_wiener_lb_v3 (hn : 43 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ChemicalGraph G) (hmin : IsMinWiener G) (hnon : ∃ v : Fin n, G.degree v < 4) :
    3 * n.choose 2 - 10 * n + minDefectV3 n ≤ wienerIndex G := by
  by_cases h49 : 49 ≤ n
  · classical
    have hdef := doubleWiener_decomp_with_far G hG.1
    have hdeg_bd := pair_defect_le_deg_sum G hG.1
    have h2W := two_mul_wienerIndex G
    have hchoose : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
    have h3choose : 3 * n * (n - 1) = 6 * n.choose 2 := by linarith
    have hmul : 7 * n ≤ n * (n - 1) := by
      have : 7 ≤ n - 1 := by omega
      nlinarith
    have hn_pos : 10 * n ≤ 3 * n.choose 2 := by omega
    let farPairs : Finset (Fin n × Fin n) :=
      (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun p => 4 ≤ G.dist p.1 p.2
    have hU_far : ∀ (U : Finset (Fin n)),
        (farPairs.filter fun p => p.1 ∈ U).card =
          ∑ u ∈ U, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
      intro U
      have hbij : (farPairs.filter fun p => p.1 ∈ U).card =
          (U.sigma fun u : Fin n => univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro ⟨u, x⟩ hp
          simp only [farPairs, mem_filter, mem_product, mem_univ, true_and] at hp
          rw [mem_sigma]; exact ⟨hp.2, mem_filter.mpr ⟨mem_univ x, hp.1⟩⟩
        · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
        · intro ⟨u, x⟩ hp
          rw [mem_sigma] at hp
          refine ⟨(u, x), ?_, rfl⟩
          simp only [farPairs, mem_filter, mem_product, mem_univ, true_and]
          exact ⟨(mem_filter.mp hp.2).2, hp.1⟩
      rw [hbij, card_sigma]
    have hU_symm : ∀ (U : Finset (Fin n)),
        (farPairs.filter fun p => p.2 ∈ U).card = (farPairs.filter fun p => p.1 ∈ U).card := by
      intro U
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [farPairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
        rw [G.dist_comm]; exact hp
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
      · intro ⟨u, v⟩ hp
        refine ⟨(v, u), ?_, rfl⟩
        simp only [farPairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
        rw [G.dist_comm]; exact hp
    have hU_union : ∀ (U : Finset (Fin n)),
        ((farPairs.filter fun p => p.1 ∈ U) ∪ (farPairs.filter fun p => p.2 ∈ U)).card ≤
          farPairs.card := by
      intro U; apply card_le_card; intro p hp
      rcases mem_union.mp hp with h1 | h2
      · exact (mem_filter.mp h1).1
      · exact (mem_filter.mp h2).1
    let gap : Fin n → ℕ := fun v => 20 - G.degree v * (G.degree v + 1)
    have hsum_eq := deg_defect_sum_eq G hG.2
    have hsub_gap : 20 * n - ∑ v : Fin n, G.degree v * (G.degree v + 1) =
        ∑ v : Fin n, gap v := by
      dsimp [gap]; omega
    have hdef_v3 : minDefectV3 n = min (2 * n - 48) (3 * n - 110) := by
      unfold minDefectV3; simp [h49]
    have hcomb : 2 * min (2 * n - 48) (3 * n - 110) ≤ (∑ v : Fin n, gap v) + farPairs.card := by
      by_cases hle2 : ∃ v : Fin n, G.degree v ≤ 2
      · obtain ⟨v0, hv0⟩ := hle2
        let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
        have hpos := hG.1.preconnected.degree_pos_of_nontrivial v0
        have hgap_ge : (if G.degree v0 = 1 then 18 else 14) ≤ ∑ v : Fin n, gap v := by
          have h0 : (if G.degree v0 = 1 then 18 else 14) ≤ gap v0 := by
            dsimp [gap]; interval_cases G.degree v0 <;> decide
          exact le_trans h0 (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v0))
        let N := G.neighborFinset v0
        let U := insert v0 N
        let A := farPairs.filter fun p => p.1 ∈ U
        let B := farPairs.filter fun p => p.2 ∈ U
        have hN : N.card = G.degree v0 := G.card_neighborFinset_eq_degree _
        have hvN : v0 ∉ N := by simp [N]
        have hnear : ∀ u ∈ U, G.dist v0 u ≤ 1 := by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · simp
          · exact (G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v0 u).mp hu)).le
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ ha hb
          simp only [A, B, farPairs, mem_filter, mem_product, mem_univ, true_and] at ha hb
          have htri : G.dist a b ≤ G.dist a v0 + G.dist v0 b := hG.1.dist_triangle
          rw [G.dist_comm (u := a) (v := v0)] at htri
          have := hnear a ha.2; have := hnear b hb.2; omega
        have hAB : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hdisj
        have hB : B.card = A.card := hU_symm U
        have hu : (A ∪ B).card ≤ farPairs.card := hU_union U
        have hd12 : G.degree v0 = 1 ∨ G.degree v0 = 2 := by omega
        rcases hd12 with hd1 | hd2
        · have hA : (n - 14) + (n - 41) ≤ A.card := by
            have heq := hU_far U
            rw [show U = insert v0 N from rfl, sum_insert hvN] at heq
            have h0 : n - 14 ≤ (univ.filter fun x : Fin n => 4 ≤ G.dist v0 x).card := by
              have hf := card_far_from_ge G hG v0; rw [hd1] at hf; omega
            have hb : n - 41 ≤
                ∑ u ∈ N, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
              calc n - 41 = ∑ _u ∈ N, (n - 41) := by simp [hN, hd1]
                _ ≤ _ := sum_le_sum fun u hu =>
                    card_far_of_ball3_le G
                      (card_ball3_adj_deg1_le G hG ((G.mem_neighborFinset v0 u).mp hu) hd1)
            change A.card = _ at heq; omega
          have hgap1 : 18 ≤ ∑ v : Fin n, gap v := by
            simp only [hd1, ite_true] at hgap_ge; exact hgap_ge
          have hmin_le : min (2 * n - 48) (3 * n - 110) ≤ 2 * n - 48 := min_le_left _ _
          omega
        · have hA : (n - 27) + 2 * (n - 45) ≤ A.card := by
            have heq := hU_far U
            rw [show U = insert v0 N from rfl, sum_insert hvN] at heq
            have h0 : n - 27 ≤ (univ.filter fun x : Fin n => 4 ≤ G.dist v0 x).card := by
              have hf := card_far_from_ge G hG v0; rw [hd2] at hf; omega
            have hb : 2 * (n - 45) ≤
                ∑ u ∈ N, (univ.filter fun x : Fin n => 4 ≤ G.dist u x).card := by
              calc 2 * (n - 45) = ∑ _u ∈ N, (n - 45) := by simp [hN, hd2]
                _ ≤ _ := sum_le_sum fun u hu =>
                    card_far_of_ball3_le G
                      (card_ball3_adj_deg2_le G hG ((G.mem_neighborFinset v0 u).mp hu)
                        (le_of_eq hd2))
            change A.card = _ at heq; omega
          have hgap2 : 14 ≤ ∑ v : Fin n, gap v := by
            simp only [hd2, show ¬(2 = 1) by omega, ite_false] at hgap_ge; exact hgap_ge
          have hmin_le : min (2 * n - 48) (3 * n - 110) ≤ 3 * n - 110 := min_le_right _ _
          omega
      · push Not at hle2
        let S3 : Finset (Fin n) := univ.filter fun v => G.degree v = 3
        have h34 : ∀ v : Fin n, G.degree v = 3 ∨ G.degree v = 4 := by
          intro v; have := hle2 v; have := hG.2 v; omega
        have hS3_pos : 0 < S3.card := by
          obtain ⟨v0, hv0⟩ := hnon
          have h3 : G.degree v0 = 3 := by have := hle2 v0; omega
          exact Finset.card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_univ v0, h3⟩⟩
        have hsum_deg_eq : ∑ v : Fin n, G.degree v + S3.card = 4 * n := by
          have hpt : ∀ v : Fin n, G.degree v + (if G.degree v = 3 then 1 else 0) = 4 := by
            intro v; rcases h34 v with h | h <;> simp [h]
          have hs := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ) fun v _ => hpt v
          simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, card_univ,
            Fintype.card_fin, smul_eq_mul] at hs
          change ∑ v : Fin n, G.degree v + S3.card = n * 4 at hs; linarith
        have heven_deg : Even (∑ v : Fin n, G.degree v) := by
          rw [G.sum_degrees_eq_twice_card_edges]; exact ⟨#G.edgeFinset, two_mul _⟩
        have hS3_even : Even S3.card := by
          rcases heven_deg with ⟨k, hk⟩; exact ⟨2 * n - k, by omega⟩
        have hS3_le2 : S3.card ≤ 2 := deficient_clique_no_four_deg3 (by omega) G hG hmin hle2
        have ht2 : S3.card = 2 := by rcases hS3_even with ⟨k, hk⟩; omega
        have hgap2 : 16 ≤ ∑ v : Fin n, gap v := by
          calc 16 = ∑ _v ∈ S3, 8 := by simp [ht2]
            _ ≤ ∑ v ∈ S3, gap v := sum_le_sum fun v hv => by
                dsimp [gap]; rw [(mem_filter.mp hv).2]
            _ ≤ ∑ v : Fin n, gap v := sum_le_sum_of_subset (subset_univ S3)
        obtain ⟨u1, u2, h12, hS3_eq⟩ := Finset.card_eq_two.mp ht2
        have hd1 : G.degree u1 = 3 := (mem_filter.mp (show u1 ∈ S3 by rw [hS3_eq]; simp)).2
        have hd2 : G.degree u2 = 3 := (mem_filter.mp (show u2 ∈ S3 by rw [hS3_eq]; simp)).2
        have hadj12 : G.Adj u1 u2 := adjacent_of_deficient G hG hmin h12 (by omega) (by omega)
        by_cases htri : ∃ z : Fin n, G.Adj u1 z ∧ G.Adj u2 z
        · obtain ⟨z, huz1, huz2⟩ := htri
          let U : Finset (Fin n) := {u1, u2}
          let A := farPairs.filter fun p => p.1 ∈ U
          let B := farPairs.filter fun p => p.2 ∈ U
          have hA_ge : 2 * (n - 28) ≤ A.card := by
            have heq := hU_far U
            rw [show U = {u1, u2} from rfl, Finset.sum_pair h12] at heq
            have hf1 := card_far_of_ball3_le G
              (card_ball3_deg3_adj_deg3_triangle_le G hG hadj12 huz1 huz2 hd1 hd2)
            have hf2 := card_far_of_ball3_le G
              (card_ball3_deg3_adj_deg3_triangle_le G hG hadj12.symm huz2 huz1 hd2 hd1)
            change A.card = _ at heq; omega
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro ⟨a, b⟩ hA hB
            simp only [A, B, U, farPairs, mem_filter, mem_product, mem_univ, true_and,
              mem_insert, mem_singleton] at hA hB
            rcases hA.2 with ha | ha <;> rcases hB.2 with hb | hb
            · subst ha; subst hb; simp at hA
            · subst ha; subst hb; have := G.dist_eq_one_iff_adj.mpr hadj12; omega
            · subst ha; subst hb; have := G.dist_eq_one_iff_adj.mpr hadj12.symm; omega
            · subst ha; subst hb; simp at hA
          have hAB : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hdisj
          have hB : B.card = A.card := hU_symm U
          have hu : (A ∪ B).card ≤ farPairs.card := hU_union U
          have hmin_le : min (2 * n - 48) (3 * n - 110) ≤ 2 * n - 48 := min_le_left _ _
          omega
        · push Not at htri
          let N1 := (G.neighborFinset u1).erase u2
          let N2 := (G.neighborFinset u2).erase u1
          have hN1_card : N1.card = 2 := by
            rw [card_erase_of_mem ((G.mem_neighborFinset u1 u2).mpr hadj12),
              G.card_neighborFinset_eq_degree, hd1]
          have hN2_card : N2.card = 2 := by
            rw [card_erase_of_mem ((G.mem_neighborFinset u2 u1).mpr hadj12.symm),
              G.card_neighborFinset_eq_degree, hd2]
          let S : Finset (Fin n) := {u1, u2}
          let U : Finset (Fin n) := S ∪ (N1 ∪ N2)
          have hdisj_N : Disjoint N1 N2 := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            exact htri z ((G.mem_neighborFinset u1 z).mp (mem_erase.mp hz1).2)
              ((G.mem_neighborFinset u2 z).mp (mem_erase.mp hz2).2)
          have hdisj_SN : Disjoint S (N1 ∪ N2) := by
            rw [Finset.disjoint_left]; intro z hzS hzN
            simp only [S, mem_insert, mem_singleton] at hzS
            rcases mem_union.mp hzN with hz1 | hz2
            · rcases hzS with rfl | rfl
              · exact (G.loopless.irrefl _
                  ((G.mem_neighborFinset _ _).mp (mem_erase.mp hz1).2)).elim
              · exact (mem_erase.mp hz1).1 rfl
            · rcases hzS with rfl | rfl
              · exact (mem_erase.mp hz2).1 rfl
              · exact (G.loopless.irrefl _
                  ((G.mem_neighborFinset _ _).mp (mem_erase.mp hz2).2)).elim
          let A := farPairs.filter fun p => p.1 ∈ U
          let B := farPairs.filter fun p => p.2 ∈ U
          have hA_ge : 2 * (n - 36) + 4 * (n - 48) ≤ A.card := by
            have heq := hU_far U
            rw [show U = S ∪ (N1 ∪ N2) from rfl, sum_union hdisj_SN, sum_union hdisj_N,
              show S = {u1, u2} from rfl, Finset.sum_pair h12] at heq
            have hf1 := card_far_of_ball3_le G (card_ball3_deg3_adj_deg3_le G hG hadj12 hd1 hd2)
            have hf2 :=
              card_far_of_ball3_le G (card_ball3_deg3_adj_deg3_le G hG hadj12.symm hd2 hd1)
            have hs1 : 2 * (n - 48) ≤
                ∑ w ∈ N1, (univ.filter fun x : Fin n => 4 ≤ G.dist w x).card := by
              calc 2 * (n - 48) = ∑ _w ∈ N1, (n - 48) := by simp [hN1_card]
                _ ≤ _ := sum_le_sum fun w hw => by
                    have hne2 : w ≠ u2 := (mem_erase.mp hw).1
                    have h1w : G.Adj u1 w := (G.mem_neighborFinset u1 w).mp (mem_erase.mp hw).2
                    exact card_far_of_ball3_le G
                      (card_ball3_adj_deg3_adj_deg3_le G hG hadj12 h1w hne2 (htri w h1w) hd1 hd2)
            have hs2 : 2 * (n - 48) ≤
                ∑ w ∈ N2, (univ.filter fun x : Fin n => 4 ≤ G.dist w x).card := by
              calc 2 * (n - 48) = ∑ _w ∈ N2, (n - 48) := by simp [hN2_card]
                _ ≤ _ := sum_le_sum fun w hw => by
                    have hne1 : w ≠ u1 := (mem_erase.mp hw).1
                    have h2w : G.Adj u2 w := (G.mem_neighborFinset u2 w).mp (mem_erase.mp hw).2
                    exact card_far_of_ball3_le G
                      (card_ball3_adj_deg3_adj_deg3_le G hG hadj12.symm h2w hne1
                        (fun h => htri w h h2w) hd2 hd1)
            change A.card = _ at heq; omega
          have hdist_core : ∀ x ∈ U, G.dist x u1 ≤ 2 ∧ G.dist x u2 ≤ 2 := by
            intro x hx
            rcases mem_union.mp hx with hxS | hxN
            · simp only [S, mem_insert, mem_singleton] at hxS
              rcases hxS with rfl | rfl
              · exact ⟨by simp, by have := G.dist_eq_one_iff_adj.mpr hadj12; omega⟩
              · exact ⟨by have := G.dist_eq_one_iff_adj.mpr hadj12.symm; omega, by simp⟩
            · rcases mem_union.mp hxN with hx1 | hx2
              · have h1x : G.Adj u1 x := (G.mem_neighborFinset u1 x).mp (mem_erase.mp hx1).2
                have d1 : G.dist x u1 = 1 := G.dist_eq_one_iff_adj.mpr h1x.symm
                have d2 : G.dist x u2 ≤ 2 :=
                  G.dist_le (Walk.cons h1x.symm (Walk.cons hadj12 .nil))
                exact ⟨by omega, d2⟩
              · have h2x : G.Adj u2 x := (G.mem_neighborFinset u2 x).mp (mem_erase.mp hx2).2
                have d2 : G.dist x u2 = 1 := G.dist_eq_one_iff_adj.mpr h2x.symm
                have d1 : G.dist x u1 ≤ 2 :=
                  G.dist_le (Walk.cons h2x.symm (Walk.cons hadj12.symm .nil))
                exact ⟨d1, by omega⟩
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro ⟨a, b⟩ ha hb
            simp only [A, B, farPairs, mem_filter, mem_product, mem_univ, true_and] at ha hb
            have hda := hdist_core a ha.2
            have hdb := hdist_core b hb.2
            have htri1 : G.dist a b ≤ G.dist a u1 + G.dist u1 b := hG.1.dist_triangle
            rw [G.dist_comm (u := u1) (v := b)] at htri1
            have htri2 : G.dist a b ≤ G.dist a u2 + G.dist u2 b := hG.1.dist_triangle
            rw [G.dist_comm (u := u2) (v := b)] at htri2
            have hclose : G.dist a b ≤ 3 := by
              by_cases ha1 : G.dist a u1 ≤ 1
              · omega
              · have ha2 : G.dist a u2 ≤ 1 := by
                  rcases mem_union.mp ha.2 with haS | haN
                  · simp only [S, mem_insert, mem_singleton] at haS
                    rcases haS with rfl | rfl
                    · simp at ha1
                    · simp
                  · rcases mem_union.mp haN with ha1' | ha2'
                    · have h1a := (G.mem_neighborFinset u1 a).mp (mem_erase.mp ha1').2
                      have := G.dist_eq_one_iff_adj.mpr h1a.symm; omega
                    · have h2a := (G.mem_neighborFinset u2 a).mp (mem_erase.mp ha2').2
                      have := G.dist_eq_one_iff_adj.mpr h2a.symm; omega
                omega
            omega
          have hAB : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hdisj
          have hB : B.card = A.card := hU_symm U
          have hu : (A ∪ B).card ≤ farPairs.card := hU_union U
          have hmin_le : min (2 * n - 48) (3 * n - 110) ≤ 3 * n - 110 := min_le_right _ _
          omega
    rw [hdef_v3, ← hsub_gap] at *
    change 2 * min (2 * n - 48) (3 * n - 110) ≤
        (20 * n - ∑ v : Fin n, G.degree v * (G.degree v + 1)) +
        ((univ ×ˢ univ : Finset (Fin n × Fin n)).filter
          fun p => 4 ≤ G.dist p.1 p.2).card at hcomb
    omega
  · have heq : minDefectV3 n = minDefect n := by
      unfold minDefectV3 minDefect; split_ifs <;> omega
    rw [heq]; exact non_4reg_min_wiener_lb hn G hG hmin hnon

end LowerBounds

section Certificate

variable {n : ℕ}

/-- Build a `SimpleGraph` on `Fin n` from a symmetric irreflexive Boolean adjacency matrix. -/
def graphOfBool (adjB : Fin n → Fin n → Bool)
    (hirr : ∀ u : Fin n, adjB u u = false)
    (hsym : ∀ u v : Fin n, adjB u v = adjB v u) : SimpleGraph (Fin n) where
  Adj u v := adjB u v = true
  symm := ⟨fun u v h => by rw [hsym v u]; exact h⟩
  loopless := ⟨fun u h => by rw [hirr u] at h; cases h⟩

instance decRel_graphOfBool (adjB : Fin n → Fin n → Bool)
    (hirr : ∀ u : Fin n, adjB u u = false)
    (hsym : ∀ u v : Fin n, adjB u v = adjB v u) :
    DecidableRel (graphOfBool adjB hirr hsym).Adj :=
  fun u v => inferInstanceAs (Decidable (adjB u v = true))

/-- Distance upper bound and connectivity from an explicit parent-index certificate. -/
lemma connected_and_dist_le_of_parent
    (G : SimpleGraph (Fin n)) (D : Fin n → Fin n → ℕ) (P : Fin n → Fin n → Fin n)
    (hself : ∀ u : Fin n, D u u = 0)
    (hstep : ∀ u v : Fin n, u ≠ v → G.Adj v (P u v) ∧ D u (P u v) + 1 = D u v) :
    (∀ u v : Fin n, G.Reachable u v) ∧ (∀ u v : Fin n, G.dist u v ≤ D u v) := by
  have hmain : ∀ k : ℕ, ∀ u v : Fin n, D u v = k →
      ∃ p : G.Walk u v, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro u v h0
      by_cases huv : u = v
      · subst huv; exact ⟨.nil, rfl⟩
      · have := (hstep u v huv).2; omega
    | succ k ih =>
      intro u v hk
      by_cases huv : u = v
      · subst huv; have := hself u; omega
      · obtain ⟨hadj, hprev⟩ := hstep u v huv
        obtain ⟨p, hp⟩ := ih u (P u v) (by omega)
        exact ⟨p.concat hadj.symm, by simp [hp]⟩
  refine ⟨fun u v => ?_, fun u v => ?_⟩
  · obtain ⟨p, _⟩ := hmain (D u v) u v rfl
    exact ⟨p⟩
  · obtain ⟨p, hp⟩ := hmain (D u v) u v rfl
    exact hp ▸ G.dist_le p

/-- Baseline certificate soundness theorem (`n ≥ 8`, threshold `B_4(n) + 6`). -/
theorem kst_conjecture2_of_parent_cert
    (hn : 8 ≤ n)
    (adjB : Fin n → Fin n → Bool)
    (hirr : ∀ u : Fin n, adjB u u = false)
    (hsym : ∀ u v : Fin n, adjB u v = adjB v u)
    (hdeg4 : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adjB u v = true).card ≤ 4)
    (D : Fin n → Fin n → ℕ)
    (P : Fin n → Fin n → Fin n)
    (hself : ∀ u : Fin n, D u u = 0)
    (hstep : ∀ u v : Fin n, u ≠ v → adjB v (P u v) = true ∧ D u (P u v) + 1 = D u v)
    (hsum : ∑ u : Fin n, ∑ v : Fin n, D u v ≤ 3 * n * (n - 1) - 20 * n + 12) :
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      ChemicalGraph H → IsMinWiener H → ∀ v : Fin n, H.degree v = 4 := by
  let G := graphOfBool adjB hirr hsym
  have ⟨hreach, hdist⟩ := connected_and_dist_le_of_parent G D P hself hstep
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : G.Connected := { preconnected := hreach, nonempty := hne }
  have hGdeg : ∀ u : Fin n, G.degree u ≤ 4 := by
    intro u
    have heq : G.neighborFinset u = Finset.univ.filter (fun v : Fin n => adjB u v = true) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]; rfl
    rw [← G.card_neighborFinset_eq_degree, heq]; exact hdeg4 u
  have hGchem : ChemicalGraph G := ⟨hconn, hGdeg⟩
  have hdW : doubleWiener G ≤ 3 * n * (n - 1) - 20 * n + 12 := by
    calc doubleWiener G = ∑ u : Fin n, ∑ v : Fin n, G.dist u v := rfl
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, D u v :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => hdist u v
      _ ≤ 3 * n * (n - 1) - 20 * n + 12 := hsum
  have h2W := two_mul_wienerIndex G
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h3choose : 3 * n * (n - 1) = 6 * n.choose 2 := by linarith
  have hmul : 7 * n ≤ n * (n - 1) := by
    have : 7 ≤ n - 1 := by omega
    nlinarith
  have hn_pos : 10 * n ≤ 3 * n.choose 2 := by omega
  have hW_le : wienerIndex G ≤ 3 * n.choose 2 - 10 * n + 6 := by omega
  intro H _ hH hmin v
  by_contra hneq
  have hlt : H.degree v < 4 := Nat.lt_of_le_of_ne (hH.2 v) hneq
  have hlb := non_4reg_chemical_wiener_lb hn H hH ⟨v, hlt⟩
  have hle := hmin G hGchem
  omega

/-- Strengthened certificate soundness theorem (`n ≥ 41`, threshold
    `B_4(n) + min (n - 20) (2 * n - 73) - 1`). -/
theorem kst_conjecture2_of_parent_cert_strong
    (hn : 41 ≤ n)
    (adjB : Fin n → Fin n → Bool)
    (hirr : ∀ u : Fin n, adjB u u = false)
    (hsym : ∀ u v : Fin n, adjB u v = adjB v u)
    (hdeg4 : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adjB u v = true).card ≤ 4)
    (D : Fin n → Fin n → ℕ)
    (P : Fin n → Fin n → Fin n)
    (hself : ∀ u : Fin n, D u u = 0)
    (hstep : ∀ u v : Fin n, u ≠ v → adjB v (P u v) = true ∧ D u (P u v) + 1 = D u v)
    (hsum : ∑ u : Fin n, ∑ v : Fin n, D u v ≤
      3 * n * (n - 1) - 20 * n + 2 * (min (n - 20) (2 * n - 73) - 1)) :
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      ChemicalGraph H → IsMinWiener H → ∀ v : Fin n, H.degree v = 4 := by
  let G := graphOfBool adjB hirr hsym
  have ⟨hreach, hdist⟩ := connected_and_dist_le_of_parent G D P hself hstep
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : G.Connected := { preconnected := hreach, nonempty := hne }
  have hGdeg : ∀ u : Fin n, G.degree u ≤ 4 := by
    intro u
    have heq : G.neighborFinset u = Finset.univ.filter (fun v : Fin n => adjB u v = true) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]; rfl
    rw [← G.card_neighborFinset_eq_degree, heq]; exact hdeg4 u
  have hGchem : ChemicalGraph G := ⟨hconn, hGdeg⟩
  have hdW : doubleWiener G ≤
      3 * n * (n - 1) - 20 * n + 2 * (min (n - 20) (2 * n - 73) - 1) := by
    calc doubleWiener G = ∑ u : Fin n, ∑ v : Fin n, G.dist u v := rfl
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, D u v :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => hdist u v
      _ ≤ 3 * n * (n - 1) - 20 * n + 2 * (min (n - 20) (2 * n - 73) - 1) := hsum
  have h2W := two_mul_wienerIndex G
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h3choose : 3 * n * (n - 1) = 6 * n.choose 2 := by linarith
  have hmul : 7 * n ≤ n * (n - 1) := by
    have : 7 ≤ n - 1 := by omega
    nlinarith
  have hn_pos : 10 * n ≤ 3 * n.choose 2 := by omega
  have hmin_pos : 1 ≤ min (n - 20) (2 * n - 73) := by omega
  have hW_le : wienerIndex G ≤ 3 * n.choose 2 - 10 * n + (min (n - 20) (2 * n - 73) - 1) := by
    omega
  intro H _ hH hmin v
  by_contra hneq
  have hlt : H.degree v < 4 := Nat.lt_of_le_of_ne (hH.2 v) hneq
  have hlb := non_4reg_chemical_wiener_lb_strong hn H hH ⟨v, hlt⟩
  have hle := hmin G hGchem
  omega

/-- Certificate using the neighbor bound for a putative nonregular minimizer. -/
theorem kst_conjecture2_of_parent_cert_neighbor
    (hn : 43 ≤ n)
    (adjB : Fin n → Fin n → Bool)
    (hirr : ∀ u : Fin n, adjB u u = false)
    (hsym : ∀ u v : Fin n, adjB u v = adjB v u)
    (hdeg4 : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adjB u v = true).card ≤ 4)
    (D : Fin n → Fin n → ℕ)
    (P : Fin n → Fin n → Fin n)
    (hself : ∀ u : Fin n, D u u = 0)
    (hstep : ∀ u v : Fin n, u ≠ v → adjB v (P u v) = true ∧ D u (P u v) + 1 = D u v)
    (hsum : ∑ u : Fin n, ∑ v : Fin n, D u v ≤
      3 * n * (n - 1) - 20 * n + 2 * (minDefect n - 1)) :
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      ChemicalGraph H → IsMinWiener H → ∀ v : Fin n, H.degree v = 4 := by
  let G := graphOfBool adjB hirr hsym
  have ⟨hreach, hdist⟩ := connected_and_dist_le_of_parent G D P hself hstep
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : G.Connected := { preconnected := hreach, nonempty := hne }
  have hGdeg : ∀ u : Fin n, G.degree u ≤ 4 := by
    intro u
    have heq : G.neighborFinset u = Finset.univ.filter (fun v : Fin n => adjB u v = true) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]; rfl
    rw [← G.card_neighborFinset_eq_degree, heq]; exact hdeg4 u
  have hGchem : ChemicalGraph G := ⟨hconn, hGdeg⟩
  have hdW : doubleWiener G ≤
      3 * n * (n - 1) - 20 * n + 2 * (minDefect n - 1) := by
    calc doubleWiener G = ∑ u : Fin n, ∑ v : Fin n, G.dist u v := rfl
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, D u v :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => hdist u v
      _ ≤ 3 * n * (n - 1) - 20 * n + 2 * (minDefect n - 1) := hsum
  have h2W := two_mul_wienerIndex G
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h3choose : 3 * n * (n - 1) = 6 * n.choose 2 := by linarith
  have hmul : 7 * n ≤ n * (n - 1) := by
    have : 7 ≤ n - 1 := by omega
    nlinarith
  have hn_pos : 10 * n ≤ 3 * n.choose 2 := by omega
  have hmin_pos : 1 ≤ minDefect n := by unfold minDefect; split <;> omega
  have hW_le : wienerIndex G ≤ 3 * n.choose 2 - 10 * n + (minDefect n - 1) := by
    omega
  intro H _ hH hmin v
  by_contra hneq
  have hlt : H.degree v < 4 := Nat.lt_of_le_of_ne (hH.2 v) hneq
  have hlb := non_4reg_min_wiener_lb hn H hH hmin ⟨v, hlt⟩
  have hle := hmin G hGchem
  omega

/-- Certificate soundness theorem using the v3.0.0 minimizer-specific lower bound `minDefectV3`. -/
theorem kst_conjecture2_of_parent_cert_v3
    (hn : 43 ≤ n)
    (adjB : Fin n → Fin n → Bool)
    (hirr : ∀ u : Fin n, adjB u u = false)
    (hsym : ∀ u v : Fin n, adjB u v = adjB v u)
    (hdeg4 : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n => adjB u v = true).card ≤ 4)
    (D : Fin n → Fin n → ℕ)
    (P : Fin n → Fin n → Fin n)
    (hself : ∀ u : Fin n, D u u = 0)
    (hstep : ∀ u v : Fin n, u ≠ v → adjB v (P u v) = true ∧ D u (P u v) + 1 = D u v)
    (hsum : ∑ u : Fin n, ∑ v : Fin n, D u v ≤
      3 * n * (n - 1) - 20 * n + 2 * (minDefectV3 n - 1)) :
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      ChemicalGraph H → IsMinWiener H → ∀ v : Fin n, H.degree v = 4 := by
  let G := graphOfBool adjB hirr hsym
  have ⟨hreach, hdist⟩ := connected_and_dist_le_of_parent G D P hself hstep
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : G.Connected := { preconnected := hreach, nonempty := hne }
  have hGdeg : ∀ u : Fin n, G.degree u ≤ 4 := by
    intro u
    have heq : G.neighborFinset u = Finset.univ.filter (fun v : Fin n => adjB u v = true) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]; rfl
    rw [← G.card_neighborFinset_eq_degree, heq]; exact hdeg4 u
  have hGchem : ChemicalGraph G := ⟨hconn, hGdeg⟩
  have hdW : doubleWiener G ≤
      3 * n * (n - 1) - 20 * n + 2 * (minDefectV3 n - 1) := by
    calc doubleWiener G = ∑ u : Fin n, ∑ v : Fin n, G.dist u v := rfl
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, D u v :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => hdist u v
      _ ≤ 3 * n * (n - 1) - 20 * n + 2 * (minDefectV3 n - 1) := hsum
  have h2W := two_mul_wienerIndex G
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have h3choose : 3 * n * (n - 1) = 6 * n.choose 2 := by linarith
  have hmul : 7 * n ≤ n * (n - 1) := by
    have : 7 ≤ n - 1 := by omega
    nlinarith
  have hn_pos : 10 * n ≤ 3 * n.choose 2 := by omega
  have hmin_pos : 1 ≤ minDefectV3 n := by unfold minDefectV3; split_ifs <;> omega
  have hW_le : wienerIndex G ≤ 3 * n.choose 2 - 10 * n + (minDefectV3 n - 1) := by omega
  intro H _ hH hmin v
  by_contra hneq
  have hlt : H.degree v < 4 := Nat.lt_of_le_of_ne (hH.2 v) hneq
  have hlb := non_4reg_min_wiener_lb_v3 hn H hH hmin ⟨v, hlt⟩
  have hle := hmin G hGchem
  omega

end Certificate

end RouteC

end
