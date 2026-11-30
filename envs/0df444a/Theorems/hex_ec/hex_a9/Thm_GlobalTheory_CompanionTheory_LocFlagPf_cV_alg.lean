-- Prove2me | Theorems.hex_ec.hex_a9.Thm_GlobalTheory_CompanionTheory_LocFlagPf_cV_alg
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.cV_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:03:01.550661+00:00
-- url     : https://prove2.me/theorems/eca9cb34-d7f0-56e0-8855-20f3c61d2e67
-- title:
--   Loc Flag Pf: c V alg
-- statement:
--   The Loc Flag Pf construction uses the c V alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L139-L140

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.LocFlagPf.cV_alg (v : InfinitePlace E) (x : E) : cV v (algebraMap E (GlobalTheory.CuspRep.Ad E) x) = v.embedding x := by sorry
