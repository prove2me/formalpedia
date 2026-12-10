-- Prove2me | Theorems.hex_f8.hex_82.Thm_Formalism_L2_Col_til_tmv_colDia
-- name    : Formalism.L2.Col.til_tmv_colDia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T01:04:10.331377+00:00
-- url     : https://prove2.me/theorems/f882288c-b977-53cd-9ee2-8fa1457e0538
-- title:
--   Col: til tmv col Dia
-- statement:
--   The Col construction uses the til tmv col Dia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilB.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilB.lean#L107-L111

import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.til_tmv_colDia (hPr : Pr.Ok) (R : Ranks) (u : Pr.Word) (P : Pr.vT u) :
    ((colDia R u R.m P : (𝓞 X.E ⧸ P.1.asIdeal)ˣ) : 𝓞 X.E ⧸ P.1.asIdeal) = Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)) := by sorry
