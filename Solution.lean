/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter
open scoped Topology

namespace Set

@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, S.HasDensity α A

end Set

namespace Erdos859

/--
`DivisorSumSet t` is the set of natural numbers `n` such that `t` can be represented as
a sum of distinct divisors of `n`.
-/
def DivisorSumSet (t : ℕ) := { n : ℕ | ∃ s ⊆ Nat.divisors n, t = ∑ i ∈ s, i }

open Asymptotics Filter

/-- Every natural number `t` is the sum of a finite set of distinct positive integers
in `Finset.Icc 1 t` (via its binary expansion). -/
private lemma exists_subset_Icc_sum_eq (t : ℕ) :
    ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 t ∧ ∑ i ∈ s, i = t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{t}, Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩), by simp⟩

/-- A periodic predicate on `ℕ` modulo `L > 0` has exact rational natural density
`R.card / L`, where `R = (Finset.range L).filter P`. -/
private lemma hasDensity_periodic {P : ℕ → Prop} [DecidablePred P] {L : ℕ} (hL : 0 < L)
    (hper : ∀ n, P n ↔ P (n % L)) :
    {n : ℕ | P n}.HasDensity
      (((Finset.range L).filter P).card / (L : ℝ)) := by
  let R : Finset ℕ := (Finset.range L).filter P
  have hcount : ∀ N : ℕ,
      (N / L) * R.card ≤ ({n : ℕ | P n} ∩ Set.Iio N).ncard ∧
      ({n : ℕ | P n} ∩ Set.Iio N).ncard ≤ (N / L + 1) * R.card := by
    intro N
    have hcard_eq : ({n : ℕ | P n} ∩ Set.Iio N).ncard =
        ((Finset.range N).filter P).card := by
      rw [show ({n : ℕ | P n} ∩ Set.Iio N) = ↑((Finset.range N).filter P) by
        ext n; simp [and_comm]]
      exact Set.ncard_coe_finset _
    rw [hcard_eq]
    have hblock : ∀ q : ℕ, ((Finset.range (q * L)).filter P).card = q * R.card := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, Finset.range_add_eq_union, Finset.filter_union,
          Finset.card_union_of_disjoint]
        · rw [ih, Nat.succ_mul]
          congr 1
          rw [Finset.filter_map, Finset.card_map]
          congr 1
          ext r
          simp only [Finset.mem_filter, Finset.mem_range, R, Function.comp_apply,
            addLeftEmbedding_apply, and_congr_right_iff]
          intro _
          rw [hper (q * L + r), hper r, mul_comm q L, Nat.mul_add_mod]
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map,
            addLeftEmbedding_apply] at hx1 hx2
          obtain ⟨⟨r, _, rfl⟩, _⟩ := hx2
          omega
    constructor
    · calc (N / L) * R.card
          = ((Finset.range ((N / L) * L)).filter P).card := (hblock (N / L)).symm
        _ ≤ ((Finset.range N).filter P).card :=
            Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.range_mono (Nat.div_mul_le_self N L)))
    · calc ((Finset.range N).filter P).card
          ≤ ((Finset.range ((N / L + 1) * L)).filter P).card :=
            Finset.card_le_card (Finset.filter_subset_filter _
              (Finset.range_mono (by
                have := Nat.lt_mul_div_succ N hL
                rw [mul_comm] at this
                exact this.le)))
        _ = (N / L + 1) * R.card := hblock (N / L + 1)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio, Nat.card_Iio]
  have hlow : ∀ N : ℕ, 1 ≤ N →
      (R.card : ℝ) / L - (R.card : ℝ) / N ≤ (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) / N := by
    intro N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (N / L) * R.card ≤ ({n : ℕ | P n} ∩ Set.Iio N).ncard := (hcount N).1
    have h2 : N < (N / L + 1) * L := by
      have := Nat.lt_mul_div_succ N hL
      rwa [mul_comm] at this
    have h1R : ((N / L : ℕ) : ℝ) * (R.card : ℝ) ≤ (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) := by
      exact_mod_cast h1
    have h2R : (N : ℝ) ≤ (((N / L : ℕ) : ℝ) + 1) * (L : ℝ) := by exact_mod_cast h2.le
    rw [div_sub_div _ _ hLR.ne' hNR.ne', div_le_div_iff₀ (by positivity) hNR]
    have hR0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
    have hstep1 : (R.card : ℝ) * (N : ℝ) ≤ (((N / L : ℕ) : ℝ) + 1) * (L : ℝ) * (R.card : ℝ) := by
      nlinarith
    have hstep2 : (R.card : ℝ) * (N : ℝ) - (L : ℝ) * (R.card : ℝ) ≤
        (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) * (L : ℝ) := by
      have : ((N / L : ℕ) : ℝ) * (R.card : ℝ) * (L : ℝ) ≤
          (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right h1R hLR.le
      linarith
    calc ((R.card : ℝ) * (N : ℝ) - (L : ℝ) * (R.card : ℝ)) * (N : ℝ)
        ≤ (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) * (L : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hstep2 hNR.le
      _ = (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) * ((L : ℝ) * (N : ℝ)) := by ring
  have hup : ∀ N : ℕ, 1 ≤ N →
      (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) / N ≤ (R.card : ℝ) / L + (R.card : ℝ) / N := by
    intro N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : ({n : ℕ | P n} ∩ Set.Iio N).ncard ≤ (N / L + 1) * R.card := (hcount N).2
    have h2 : (N / L) * L ≤ N := Nat.div_mul_le_self N L
    have h1R : (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) ≤ (((N / L : ℕ) : ℝ) + 1) * (R.card : ℝ) := by
      exact_mod_cast h1
    have h2R : ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    rw [div_add_div _ _ hLR.ne' hNR.ne', div_le_div_iff₀ hNR (by positivity)]
    have hR0 : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
    have hstep1 : ((N / L : ℕ) : ℝ) * (L : ℝ) * (R.card : ℝ) ≤ (N : ℝ) * (R.card : ℝ) := by
      nlinarith
    have hstep2 : (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) * (L : ℝ) ≤
        (R.card : ℝ) * (N : ℝ) + (L : ℝ) * (R.card : ℝ) := by
      have : (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) * (L : ℝ) ≤
          (((N / L : ℕ) : ℝ) + 1) * (R.card : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right h1R hLR.le
      linarith
    calc (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) * ((L : ℝ) * (N : ℝ))
        = (({n : ℕ | P n} ∩ Set.Iio N).ncard : ℝ) * (L : ℝ) * (N : ℝ) := by ring
      _ ≤ ((R.card : ℝ) * (N : ℝ) + (L : ℝ) * (R.card : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hstep2 hNR.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (eventually_atTop.2 ⟨1, hlow⟩) (eventually_atTop.2 ⟨1, hup⟩)
  · have h0 : Tendsto (fun N : ℕ => (R.card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (R.card : ℝ)
    simpa using tendsto_const_nhds.sub h0
  · have h0 : Tendsto (fun N : ℕ => (R.card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (R.card : ℝ)
    simpa using tendsto_const_nhds.add h0

/-- If two sets `S, T ⊆ ℕ` agree on all positive naturals, they have the same natural density. -/
private lemma hasDensity_of_eq_pos {S T : Set ℕ} {α : ℝ}
    (heq : ∀ n : ℕ, n ≠ 0 → (n ∈ S ↔ n ∈ T)) (hT : T.HasDensity α) :
    S.HasDensity α := by
  have hdiff : ∀ N : ℕ, 1 ≤ N →
      |S.partialDensity Set.univ N - T.partialDensity Set.univ N| ≤ 1 / (N : ℝ) := by
    intro N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter,
      Set.ncard_Iio, Nat.card_Iio]
    rw [← sub_div, abs_div, abs_of_pos hNR]
    gcongr
    have hsub1 : S ∩ Set.Iio N ⊆ (T ∩ Set.Iio N) ∪ {0} := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨(heq x hx0).mp hx.1, hx.2⟩
    have hsub2 : T ∩ Set.Iio N ⊆ (S ∩ Set.Iio N) ∪ {0} := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨(heq x hx0).mpr hx.1, hx.2⟩
    have hfinS : (S ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    have hfinT : (T ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    have hle1 : (S ∩ Set.Iio N).ncard ≤ (T ∩ Set.Iio N).ncard + 1 := by
      calc (S ∩ Set.Iio N).ncard
          ≤ ((T ∩ Set.Iio N) ∪ {0}).ncard := Set.ncard_le_ncard hsub1 (hfinT.union (Set.finite_singleton 0))
        _ ≤ (T ∩ Set.Iio N).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
        _ = (T ∩ Set.Iio N).ncard + 1 := by simp
    have hle2 : (T ∩ Set.Iio N).ncard ≤ (S ∩ Set.Iio N).ncard + 1 := by
      calc (T ∩ Set.Iio N).ncard
          ≤ ((S ∩ Set.Iio N) ∪ {0}).ncard := Set.ncard_le_ncard hsub2 (hfinS.union (Set.finite_singleton 0))
        _ ≤ (S ∩ Set.Iio N).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
        _ = (S ∩ Set.Iio N).ncard + 1 := by simp
    have hle1R : ((S ∩ Set.Iio N).ncard : ℝ) ≤ ((T ∩ Set.Iio N).ncard : ℝ) + 1 := by exact_mod_cast hle1
    have hle2R : ((T ∩ Set.Iio N).ncard : ℝ) ≤ ((S ∩ Set.Iio N).ncard : ℝ) + 1 := by exact_mod_cast hle2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hzero : Tendsto (fun N : ℕ => S.partialDensity Set.univ N - T.partialDensity Set.univ N)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
    exact eventually_atTop.2 ⟨1, fun N hN => by simpa [Real.norm_eq_abs] using hdiff N hN⟩
  have hsum := hzero.add hT
  simpa [Set.HasDensity] using hsum

/--
An easy sanity check is to prove that for every natural number `t` the density `dₜ` is
a positive number.
Hint: investigate some multiplicative structure of `DivisorSumSet t`.
-/
lemma erdos_859.variants.positive_density (t : ℕ) :
    (DivisorSumSet t).HasPosDensity := by
  let S : Finset (Finset ℕ) := (Finset.Icc 1 t).powerset.filter (fun s => ∑ i ∈ s, i = t)
  let K : Finset ℕ := S.image (fun s => s.lcm id)
  have hK_ne : K.Nonempty := by
    obtain ⟨s, hs_sub, hs_sum⟩ := exists_subset_Icc_sum_eq t
    refine ⟨s.lcm id, Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hs_sub, hs_sum⟩, rfl⟩⟩
  have hK_pos : ∀ k ∈ K, 0 < k := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    have hs_sub : s ⊆ Finset.Icc 1 t := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨i, hi, hi0⟩ := h0
    have := (Finset.mem_Icc.mp (hs_sub hi)).1
    change i = 0 at hi0
    omega
  let L : ℕ := K.lcm id
  have hL_pos : 0 < L := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨k, hk, hk0⟩ := h0
    exact (hK_pos k hk).ne' hk0
  let P : ℕ → Prop := fun n => ∃ k ∈ K, k ∣ n
  have hper : ∀ n : ℕ, P n ↔ P (n % L) := by
    intro n
    constructor
    · rintro ⟨k, hk, hkn⟩
      have hkL : k ∣ L := Finset.dvd_lcm hk
      exact ⟨k, hk, (Nat.dvd_mod_iff hkL).mpr hkn⟩
    · rintro ⟨k, hk, hkn⟩
      have hkL : k ∣ L := Finset.dvd_lcm hk
      exact ⟨k, hk, (Nat.dvd_mod_iff hkL).mp hkn⟩
  have heq : ∀ n : ℕ, n ≠ 0 → (n ∈ DivisorSumSet t ↔ n ∈ {m : ℕ | P m}) := by
    intro n hn
    constructor
    · rintro ⟨s, hs_sub, hs_sum⟩
      have hs_Icc : s ⊆ Finset.Icc 1 t := by
        intro i hi
        have hdiv : i ∈ n.divisors := hs_sub hi
        have hi_pos : 1 ≤ i := Nat.pos_of_mem_divisors hdiv
        have hi_le : i ≤ t := by
          rw [hs_sum]
          exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hi
        exact Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩
      refine ⟨s.lcm id, Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hs_Icc, hs_sum.symm⟩, rfl⟩, ?_⟩
      exact Finset.lcm_dvd fun i hi => Nat.dvd_of_mem_divisors (hs_sub hi)
    · rintro ⟨k, hk, hkn⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
      have hs_sum : ∑ i ∈ s, i = t := (Finset.mem_filter.mp hs).2
      refine ⟨s, fun i hi => ?_, hs_sum.symm⟩
      exact Nat.mem_divisors.mpr ⟨(Finset.dvd_lcm hi).trans hkn, hn⟩
  have hR_pos : 0 < ((Finset.range L).filter P).card := by
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL_pos, ?_⟩⟩
    obtain ⟨k, hk⟩ := hK_ne
    exact ⟨k, hk, dvd_zero k⟩
  refine ⟨((Finset.range L).filter P).card / (L : ℝ),
    div_pos (Nat.cast_pos.mpr hR_pos) (Nat.cast_pos.mpr hL_pos), ?_⟩
  exact hasDensity_of_eq_pos heq (hasDensity_periodic hL_pos hper)

end Erdos859
