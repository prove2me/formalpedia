-- Prove2me | Theorems.hex_f8.hex_db.Thm_Formalism_L2_DIV_colIn3_forms_comap
-- name    : Formalism.L2.DIV.colIn3_forms_comap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:39.79496+00:00
-- url     : https://prove2.me/theorems/f8dbed77-2637-5d31-a9a0-6252308189d6
-- title:
--   DIV: col In3 forms comap
-- statement:
--   The DIV construction uses the col In3 forms comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L178-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L178-L183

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

theorem Formalism.L2.DIV.colIn3_forms_comap (t : TupF TU) :
    (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.MtildeCSD t =
        (colIn3 W Ch sel hX v0 TC Xg S0 xiVal trIv).A.MtildeCSD (TupF.incl h t) ∧
      ∀ j, (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).A.MtCSD j t =
        (colIn3 W Ch sel hX v0 TC Xg S0 xiVal trIv).A.MtCSD j (TupF.incl h t) := by sorry
