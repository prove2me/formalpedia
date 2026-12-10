-- Prove2me | Theorems.hex_fd.hex_d3.Thm_P2M_GlobalTheory_SquareAgree_KerPCpt_pure_add__d76790f59dbb
-- name    : P2M_GlobalTheory_SquareAgree_KerPCpt_pure_add__d76790f59dbb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:14:13.287781+00:00
-- url     : https://prove2.me/theorems/fdd33801-b1c2-5a7d-afa7-3b366bfe4038
-- title:
--   P2 M Global Theory Square Agree Ker PCpt pure add  d76790f59dbb: P2 M Global Theory Square Agree Ker PCpt pure add  d76790f59dbb
-- statement:
--   The P2 M Global Theory Square Agree Ker PCpt pure add  d76790f59dbb construction uses the P2 M Global Theory Square Agree Ker PCpt pure add  d76790f59dbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawUnfoldingConstant.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawUnfoldingConstant.lean#L25-L29

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKerPD
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_68.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaPairCompactActionStatement
import Definitions.hex_6d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawUnfoldingSymmetryStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawUnfoldingConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.SquareAgree GlobalTheory.SquareAgree.KerPCpt

theorem P2M_GlobalTheory_SquareAgree_KerPCpt_pure_add__d76790f59dbb {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (f g : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.SInf F κ)
    (φ : ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, (κ → Fv F v) → ℂ) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (f + g) φ = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ + GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure g φ := by sorry

alias «GlobalTheory».«SquareAgree».«KerPCpt».«pure_add'» := P2M_GlobalTheory_SquareAgree_KerPCpt_pure_add__d76790f59dbb
