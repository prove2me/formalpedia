-- Prove2me | Theorems.hex_df.hex_5c.Thm_Formalism_L2_SG_Pf_AtPt_generic_comp
-- name    : Formalism.L2.SG.Pf.AtPt.generic_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:57:12.453464+00:00
-- url     : https://prove2.me/theorems/df5c8412-f6e6-571d-a0c0-2a4c49be29de
-- title:
--   At Pt: generic comp
-- statement:
--   The At Pt construction uses the generic comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L664-L682
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L664-L682

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type*} [Field K] {n : ℕ}

theorem Formalism.L2.SG.Pf.AtPt.generic_comp (σ : Fin (n + 1) → Fin (n + 1)) (hσ : ∀ a, σ (σ a) = a)
    {L W B : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hL : IsLo L) (hB : IsUp B)
    (hW : ∀ a b, b ≠ σ a → W a b = 0) (hWu : ∀ a, W a (σ a) ≠ 0)
    (d d' : Fin (n + 1) → K) (hd : ∀ a, d' a * d a = 1) (κ : K) (hκ : κ ≠ 0) (c : K) :
    ∃ L' U' : Matrix (Fin (n + 1)) (Fin (n + 1)) K, IsLo L' ∧ IsUp U' ∧
      κ • (Matrix.diagonal d * (L * W * B) * Matrix.diagonal d) - c • Ecorner n =
        L' * (κ • (Matrix.diagonal d * W * Matrix.diagonal d) -
          (if σ (Fin.last n) = Fin.last n then c else 0) • Ecorner n) * U' := by sorry
