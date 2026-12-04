-- Prove2me | Theorems.hex_e4.hex_3c.Thm_P2M_GlobalTheory_TwPerSelfDual_embH_apply__51f3ca3c03b7
-- name    : P2M_GlobalTheory_TwPerSelfDual_embH_apply__51f3ca3c03b7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:48:40.507348+00:00
-- url     : https://prove2.me/theorems/e43c7d33-50a6-5ea7-aae8-bfba42406b34
-- title:
--   P2 M Global Theory Tw Per Self Dual emb H apply  51f3ca3c03b7: P2 M Global Theory Tw Per Self Dual emb H apply  51f3ca3c03b7
-- statement:
--   The P2 M Global Theory Tw Per Self Dual emb H apply  51f3ca3c03b7 construction uses the P2 M Global Theory Tw Per Self Dual emb H apply  51f3ca3c03b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AltENsmulLeft.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AltENsmulLeft.lean#L19-L20

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocalStatement
import Definitions.hex_31.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNotMemDvdLocallyAway
import Definitions.hex_d6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AltENsmulLeft
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TwPerSelfDual
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Th1.H
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}

theorem P2M_GlobalTheory_TwPerSelfDual_embH_apply__51f3ca3c03b7 (emb : ι → E →+* ℂ) (δ : ℂ) (x : HomE E a b) (τ : ι) (i : Fin b) (j : Fin a) :
    embH emb δ x τ i j = δ * emb τ (x (Pi.single j 1) i) := by sorry

alias «GlobalTheory».«TwPerSelfDual».«embH_apply'» := P2M_GlobalTheory_TwPerSelfDual_embH_apply__51f3ca3c03b7
