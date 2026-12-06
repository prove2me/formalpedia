-- Prove2me | Theorems.hex_ec.hex_bf.Thm_GlobalTheory_Chain_RealIt_CompactStab_exp_iJ_mem
-- name    : GlobalTheory.Chain.RealIt.CompactStab.exp_iJ_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:53:22.672229+00:00
-- url     : https://prove2.me/theorems/ecbf55bf-000c-5b60-b46d-bb83c3bb0415
-- title:
--   Compact Stab: exp i J mem
-- statement:
--   The Compact Stab construction uses the exp i J mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemMaximalCompactOfMapsFockVectorToFock.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemMaximalCompactOfMapsFockVectorToFock.lean#L57-L64

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_fb.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemMaximalCompactOfMapsFockVectorToFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.CompactStab
open scoped ComplexOrder
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Chain.RealIt.CompactStab.exp_iJ_mem (t : ℝ) : NormedSpace.exp (t • (Complex.I • Formalism.REAL.Jm ε)) ∈ Formalism.REAL.Kset ε := by sorry
