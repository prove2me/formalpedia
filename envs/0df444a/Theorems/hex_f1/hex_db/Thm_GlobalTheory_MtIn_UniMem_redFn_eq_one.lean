-- Prove2me | Theorems.hex_f1.hex_db.Thm_GlobalTheory_MtIn_UniMem_redFn_eq_one
-- name    : GlobalTheory.MtIn.UniMem.redFn_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:48:59.066994+00:00
-- url     : https://prove2.me/theorems/f1db214a-6b3c-5887-8375-704fb1559699
-- title:
--   Uni Mem: red Fn eq one
-- statement:
--   The Uni Mem construction uses the red Fn eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceResidueMapUnitCharacter.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceResidueMapUnitCharacter.lean#L41-L49

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceDoubleCosetOperatorsCommuteSpherical
import Definitions.hex_33.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGlintOfEntries
import Definitions.hex_57.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceResidueMapUnitCharacter
import Theorems.hex_b7.hex_7a.Thm_GlobalTheory_LevSplit_redFn_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtIn GlobalTheory.MtIn.UniMem
open ReciprocityTheory.Aut

theorem GlobalTheory.MtIn.UniMem.redFn_eq_one (D : D7) (s : SplitPlace D.host.E) (κ : Formalism.AUTREP.GAf D.host.E D.R.nV)
    (hU : κ ∈ Umax D.host.E D.R.nV) (hκ : TrivOutside {s.v} κ) (PP : Pl D.host.E) (hP : ¬ NG.OverPl PP s.v) :
    redFn (1 : GL (Fin D.R.nV) (EAf D)) PP (km D D.R.nV κ) = 1 := by sorry
