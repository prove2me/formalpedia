-- Prove2me | Theorems.hex_dd.hex_a9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_KInf_kAt_comm_8fed1eb16cb5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_KInf_kAt_comm_8fed1eb16cb5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:20.563478+00:00
-- url     : https://prove2.me/theorems/dda9adac-c48e-58be-ae5e-d3c2dae06b94
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part KInf k At comm 8fed1eb16cb5: P2 M Global Theory Companion Theory Hypotheses  Levi Part KInf k At comm 8fed1eb16cb5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part KInf k At comm 8fed1eb16cb5 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part KInf k At comm 8fed1eb16cb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsKInfEqMul.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsKInfEqMul.lean#L25-L28

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_b5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormAvgTypeOtherPlace
import Definitions.hex_8e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsKInfEqMul
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.KInf
open GlobalTheory.Published.AutFin
variable {D : D7}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {ε : D.what₂.Tau → Fin V.rank → Bool}
  {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_KInf_kAt_comm_8fed1eb16cb5 (hθ : IsInfFam θ) (hfr : IsFrameFam V ε fr) {τ τ' : D.what₂.Tau} (hne : τ' ≠ τ) (k : Formalism.REAL.KG (ε τ))
    (k' : Formalism.REAL.KG (ε τ')) :
    Commute (kAt θ V τ (ε τ) (fr τ) k) (kAt θ V τ' (ε τ') (fr τ') k') := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«KInf».«kAt_comm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_KInf_kAt_comm_8fed1eb16cb5
