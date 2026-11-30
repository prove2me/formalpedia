-- Prove2me | Theorems.hex_ea.hex_93.Thm_Formalism_MainNotions_product_first_zeroth_parts_chain_comm
-- name    : Formalism.MainNotions.product_first_zeroth_parts.chain_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:03.837317+00:00
-- url     : https://prove2.me/theorems/ea936d3f-8670-5946-bd94-2e16e3658aee
-- title:
--   product first zeroth parts: chain comm
-- statement:
--   The product first zeroth parts construction uses the chain comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L957-L974
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L957-L974

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}

theorem Formalism.MainNotions.product_first_zeroth_parts.chain_comm (hF : FiSt D u) (hKF : KFi D u) (h : LevelChainUOperatorCommutation D u) (l : List (D.mem u).A.vT) :
    ∀ j, j ≤ D.R.m → ∀ n, ∀ φ ∈ (D.fm u).Fi 0,
      ((((D.mem u).A.T : ℂ) ^ sT D.R) ^ l.length) ^ Ex j n • chL D u j ((Ul D u 0 l ^ (n + j)) φ) =
        (Ul D u j l ^ n) (chUK D u l j φ) := by sorry
