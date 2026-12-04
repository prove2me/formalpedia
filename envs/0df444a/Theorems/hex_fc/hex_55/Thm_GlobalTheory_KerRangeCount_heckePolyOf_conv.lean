-- Prove2me | Theorems.hex_fc.hex_55.Thm_GlobalTheory_KerRangeCount_heckePolyOf_conv
-- name    : GlobalTheory.KerRangeCount.heckePolyOf_conv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:09:02.794207+00:00
-- url     : https://prove2.me/theorems/fc55412f-32a1-51e5-92b4-e037f3d00101
-- title:
--   Ker Range Count: hecke Poly Of conv
-- statement:
--   The Ker Range Count construction uses the hecke Poly Of conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardKerSubspacesAndHeckePolyOfConvolution.lean#L45-L66

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount

theorem GlobalTheory.KerRangeCount.heckePolyOf_conv (L : Type) [Field L] (q n t : ℕ) (a : ℕ → L) (ν s : L)
    (ha : ∀ j, n < j → a j = 0) :
    heckePolyOf (n + t) q (fun d => ∑ j ∈ Finset.range (d + 1), (q : L) ^ ((n - j) * (d - j)) *
        (gaussBin q t (d - j) : L) * ν ^ (d - j) * s ^ j * a j) =
      (heckePolyOf n q a).comp (C s * X) * blockPoly (ν * (q : L) ^ n) q t := by sorry
