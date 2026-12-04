-- Prove2me | Theorems.hex_f4.hex_c9.Thm_Formalism_L2_DIV_colSide3_lifts_comap
-- name    : Formalism.L2.DIV.colSide3_lifts_comap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:54.598695+00:00
-- url     : https://prove2.me/theorems/f4c9fc52-1360-5a05-bc47-4a36391d76db
-- title:
--   DIV: col Side3 lifts comap
-- statement:
--   The DIV construction uses the col Side3 lifts comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L313-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L313-L324

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
variable (v0 : InfinitePlace X.K) {TU TC : Finset (Tup X.F X.E X.K S)} (h : TU ⊆ TC)
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
variable (Zs : DefSub (colFam3 W Ch sel hX v0 TC Xg S0 xiVal trIv).amb3)

theorem Formalism.L2.DIV.colSide3_lifts_comap (P : Col.LevFam X.E X.K R.r Pr.vGs) (j : Fin R.m) (t : TupF TU) :
    (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).dZ j t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).dZ j (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).HT j t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).HT j (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).XT j t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).XT j (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).Tl j t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).Tl j (TupF.incl h t) ∧
      (colSide3 W Ch sel hX v0 TU Xg S0 xiVal trIv P (colSubRes3 W Ch sel hX v0 h Xg S0 xiVal trIv Zs)).Zp j t =
        (colSide3 W Ch sel hX v0 TC Xg S0 xiVal trIv P Zs).Zp j (TupF.incl h t) := by sorry
