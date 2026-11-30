-- Prove2me | solution 1 for MagnitudeMirror.zeroInfo_congr_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T00:02:26.056707+00:00
-- url     : https://prove2.me/submissions/47aad3e0-0354-49af-8589-ca72c542a4ae

-- Sol generated from Combinatorics/MagnitudeMirrorSeal.lean
import Mathlib
import Definitions.hex_11.hex_1d.Def_Combinatorics_MagnitudeMirrorSeal
import Definitions.hex_f6.hex_60.Def_Combinatorics_Round11FingerprintInformation
/-
# Round-70 #6 — the magnitude-mirror seal: energy-ascent sensors are structural,
# spectral summaries are mirrors of `N`, and only the positional oracle survives

Formal companion to the round-70 correction round (exps 549 + 551), which
*retracted* the "energy-ascent channel" of papers 193/195 and re-sealed the
Pythagorean/Fermat tree against every realized probe class.

The experimental report contains three separate claims.  This file turns each of
them into an exact, finitary theorem, using the catalog's counting notion of
independence `Round11.ZeroInfo` (`Combinatorics.Round11FingerprintInformation`)
as the common currency — `ZeroInfo Ω T S` says that every joint fibre of the
statistic `T` and the secret `S` on the instance set `Ω` has exactly the product
cardinality, i.e. the empirical mutual information is *exactly* `0`, not merely
small.

* **The energy-ascent artifact (exp549).**  With `E(a) = a² − N` and the
  isqrt-anchored window `a_j = ⌊√N⌋ + j`, the sign of `E` on the window is
  completely determined *before* any arithmetic of `N` enters:
  `energy_anchor_nonpos` and `energy_pos_of_index_pos` show `E(a₀) ≤ 0 < E(a_j)`
  for every `j ≥ 1`.  So the zero crossing sits between `j = 0` and `j = 1`
  (at `√N`) for **every** `N`, never at `j = d`
  (`no_sign_change_at_positive_offset`).  Consequently the whole sign vector of
  the window is a *constant* function of `N` on any family of non-squares
  (`signVector_const`), and therefore carries exactly zero information about any
  secret whatsoever (`bracket_sensor_zeroInfo`), as does any post-processing of
  it (`bracket_sensor_zeroInfo_postprocessed`).  This is the formal content of
  the measured `MI(hits;b₁) = 0.000000`.
* **The Fermat square-hit is the real event.**  `fermat_hit_of_factorization`
  and `fermat_hit_factorization` show the *hit* `E(a) = b²` — not the sign
  change — is equivalent to a factorization `N = (a−b)(a+b)`, and
  `hit_at_anchor_iff_isSquare` shows the anchor itself is a hit precisely for
  perfect squares.
* **The magnitude mirror (exp551).**  A feature that is a deterministic function
  of `N`'s magnitude inherits *all* of its information from the magnitude
  (`zeroInfo_of_mirror`), is *exactly* as informative as the magnitude when the
  reparametrisation is injective — in particular strictly monotone, e.g. `log N`
  versus any increasing rescaling of it (`zeroInfo_congr_of_injective`,
  `zeroInfo_congr_of_strictMono`) — and collapses to *exactly* zero information
  inside every magnitude cell (`mirror_conditional_zeroInfo`).
* **The method lesson, as a theorem.**  `stratification_is_not_transfer`
  exhibits an explicit instance set on which a magnitude mirror has *nonzero*
  unconditional information yet *exactly zero* information inside every
  magnitude cell: marginal signal from a deterministic function of `N` is scale
  stratification, not transfer.  This is why a row-shuffle permutation null is
  the wrong null.
* **What survives: the positional oracle.**  For the factor-derived oracle bit
  `1{d ≤ B}` the empirical below-threshold fraction is monotone in `B`
  (`belowFrac_monotone`), its capacity is at most one bit
  (`oracle_capacity_le_log_two`, and the counting form
  `oracle_bit_pigeonhole`), it ascends below the median and descends above it
  (`oracle_capacity_ascending`, `oracle_capacity_descending`), and the peak is
  attained exactly at balance (`oracle_capacity_eq_log_two_iff`) — the formal
  shape of the measured profile "peak `0.4798` at `B ≈ 22758`".  Crucially the
  oracle bit is **not** a magnitude mirror (`positional_oracle_not_mirror`), so
  it is not killed by the exp551 argument, and it is genuinely informative
  (`positional_oracle_informative`).
-/

open MagnitudeMirror

open Finset Round11

/-! ## 1. The energy function of the isqrt-anchored window -/










/-! ## 2. The Fermat square-hit is the real event -/






/-! ## 3. Bracket / sign-count sensors are structural: exact zero information -/





variable {α : Type*} {β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]




/-! ## 4. General information calculus for `ZeroInfo` -/








/-! ## 5. The method lesson: stratification is not transfer -/


/-! ## 6. What survives: the factor-derived positional oracle -/













open MagnitudeMirror in
theorem solution{Ω : Finset α} {F : α → β} {S : α → γ} {g : β → δ}
    (hg : Function.Injective g) :
    ZeroInfo Ω (fun w => g (F w)) S ↔ ZeroInfo Ω F S := by
  classical
  constructor
  · intro hz t s
    have h1 : Ω.filter (fun w => g (F w) = g t ∧ S w = s)
        = Ω.filter (fun w => F w = t ∧ S w = s) :=
      Finset.filter_congr (fun w _ => by
        constructor
        · rintro ⟨h, hs⟩; exact ⟨hg h, hs⟩
        · rintro ⟨h, hs⟩; exact ⟨by rw [h], hs⟩)
    have h2 : Ω.filter (fun w => g (F w) = g t) = Ω.filter (fun w => F w = t) :=
      Finset.filter_congr (fun w _ => by
        constructor
        · intro h; exact hg h
        · intro h; rw [h])
    have := hz (g t) s
    rwa [h1, h2] at this
  · intro hz d s
    by_cases hd : ∃ t, g t = d
    · obtain ⟨t, rfl⟩ := hd
      have h1 : Ω.filter (fun w => g (F w) = g t ∧ S w = s)
          = Ω.filter (fun w => F w = t ∧ S w = s) :=
        Finset.filter_congr (fun w _ => by
          constructor
          · rintro ⟨h, hs⟩; exact ⟨hg h, hs⟩
          · rintro ⟨h, hs⟩; exact ⟨by rw [h], hs⟩)
      have h2 : Ω.filter (fun w => g (F w) = g t) = Ω.filter (fun w => F w = t) :=
        Finset.filter_congr (fun w _ => by
          constructor
          · intro h; exact hg h
          · intro h; rw [h])
      rw [h1, h2]
      exact hz t s
    · push_neg at hd
      have h1 : Ω.filter (fun w => g (F w) = d ∧ S w = s) = ∅ :=
        Finset.filter_false_of_mem (fun w _ hc => hd (F w) hc.1)
      have h2 : Ω.filter (fun w => g (F w) = d) = ∅ :=
        Finset.filter_false_of_mem (fun w _ hc => hd (F w) hc)
      rw [h1, h2]
      simp
