-- Prove2me | Theorems.hex_fb.hex_9b.Thm_GlobalTheory_WeylBij_weyl_hasOpB
-- name    : GlobalTheory.WeylBij.weyl_hasOpB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:08:12.807476+00:00
-- url     : https://prove2.me/theorems/fb9bac4b-1901-5b9e-8f84-163a22dabafd
-- title:
--   Weyl Bij: weyl has Op B
-- statement:
--   The Weyl Bij construction uses the weyl has Op B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylElementOperatorBijective.lean#L53-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylElementOperatorBijective.lean#L53-L233

import Mathlib
import Definitions.hex_12.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOpBOfMemClosure
import Definitions.hex_e4.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementHasRationalWeilOperatorAdelicFourier
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Definitions.hex_3e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceMemSpanPureTensorsStatement
import Definitions.hex_6e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierInversionUpToConstantStatement
import Definitions.hex_84.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanFourierInversionConstantStatement
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementOperatorBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.WeylBij
open GlobalTheory.WeylFourier GlobalTheory.RatWeilOp
open scoped Classical

theorem GlobalTheory.WeylBij.weyl_hasOpB : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → (∀ᶠ v in cofinite, PsiUnr ψ v) →
    (∀ v : Pl F, ∃ x, psiLoc ψ v x ≠ 1) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    GlobalTheory.SympChangeBij.HasOpB ψ (GlobalTheory.SympChange.weylM (F := F) (κ := κ)) := by sorry
