-- Prove2me | Theorems.hex_ef.hex_68.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_pol_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chain_pol_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:25:07.483459+00:00
-- url     : https://prove2.me/theorems/ef68448b-223f-5d66-8a4e-daac7565ddfb
-- title:
--   Pf: chain pol prod
-- statement:
--   The Pf construction uses the chain pol prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L52-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L52-L64

import Definitions.hex_61.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreSys
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [instance] PreSys.finC PreSys.finM

theorem Formalism.MainNotions.ColumnSystems.Pf.chain_pol_prod (K : Type) [CommRing K] {ι κ : Type} {n : ℕ} (s : Finset κ) (d : κ → ι → ℕ)
    (P : κ → MvPolynomial (ι × Fin n) K) (h : ∀ a ∈ s, P a ∈ Pol K n (d a)) :
    ∏ a ∈ s, P a ∈ Pol K n (fun i => ∑ a ∈ s, d a i) := by sorry
