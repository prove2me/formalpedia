-- Prove2me | Theorems.hex_ec.hex_52.Thm_GlobalTheory_DeRham_crysLo_mem_Fil
-- name    : GlobalTheory.DeRham.crysLo_mem_Fil
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:44:23.429435+00:00
-- url     : https://prove2.me/theorems/ec52cb44-2aee-5179-8ff2-24f2646a5b08
-- title:
--   De Rham: crys Lo mem Fil
-- statement:
--   The De Rham construction uses the crys Lo mem Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupLiftTangentCompatibility.lean#L157-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupLiftTangentCompatibility.lean#L157-L173

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibility
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
open GlobalTheory.Cris GlobalTheory.Published GlobalTheory.Published.AbelianDeRham TensorProduct
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]
variable {C : Over (Sp (DualNumber R))} [GrpObj C] {φ : C.left ⟶ A.left} {j : A.left ⟶ C.left}

theorem GlobalTheory.DeRham.crysLo_mem_Fil (P : AbelianDeRham) {A' : Over (Sp (DualNumber R))} [GrpObj A'] {g : ℕ}
    (hA : IsAbelianScheme A') (hg : SmoothOfRelativeDimension g A'.hom) {i : A.left ⟶ A'.left}
    (h : IsGrpPullback A A' (epsRed R) i) {d : Crys (epsDP R) (epsRed R) A} (hd : d ∈ liftFil (epsDP R) h) :
    crysLo d ∈ Fil A := by sorry
