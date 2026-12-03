-- Prove2me | Theorems.hex_f4.hex_2f.Thm_Formalism_L2_Col_blockOk_firstValA
-- name    : Formalism.L2.Col.blockOk_firstValA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:59:54.053633+00:00
-- url     : https://prove2.me/theorems/f42f6f94-e90d-5848-a36f-c75266e49470
-- title:
--   Col: block Ok first Val A
-- statement:
--   The Col construction uses the block Ok first Val A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L636-L641
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L636-L641

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open Polynomial
variable {L : Type} [Field L]
variable {Pl : Type}

theorem Formalism.L2.Col.blockOk_firstValA {K Pl : Type} [Field K] [CharZero K] (muV etaV : Pl → Kˣ) {q : Pl → ℕ} (r : ℕ) {t : ℕ}
    (ht : 1 ≤ t) (hq : ∀ P, q P ≠ 0) : BlockOk t [fun P => firstValA muV etaV q r P] := by sorry
