-- Prove2me | Theorems.hex_ef.hex_64.Thm_P2M_Formalism_L2_Th1_H_Inh_idxU__3836e5176273
-- name    : P2M_Formalism_L2_Th1_H_Inh_idxU__3836e5176273
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:37.066382+00:00
-- url     : https://prove2.me/theorems/ef64a476-70ac-558a-85e9-20d65f61500a
-- title:
--   P2 M Formalism L2 Th1 H Inh idx U  3836e5176273: P2 M Formalism L2 Th1 H Inh idx U  3836e5176273
-- statement:
--   The P2 M Formalism L2 Th1 H Inh idx U  3836e5176273 construction uses the P2 M Formalism L2 Th1 H Inh idx U  3836e5176273 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L151-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L151-L162

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)

theorem P2M_Formalism_L2_Th1_H_Inh_idxU__3836e5176273 (m : Type) [Finite m] :
    relIdx (imgLat (smulU m : (m → ℂ) →ₗ[ℂ] (m → ℂ)) (stdLat L7 m)) (stdLat L7 m) ≠ 0 := by sorry

alias «Formalism».«L2».«Th1».«H».«Inh».«idxU₂» := P2M_Formalism_L2_Th1_H_Inh_idxU__3836e5176273
