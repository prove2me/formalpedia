-- Prove2me | Theorems.hex_e2.hex_7d.Thm_P2M_GlobalTheory_Mean4O_Cover_valAt___6c5cf57344ff
-- name    : P2M_GlobalTheory_Mean4O_Cover_valAt___6c5cf57344ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:49:52.592479+00:00
-- url     : https://prove2.me/theorems/e27d3a7d-70fe-5f79-ad84-4ae96af28cf4
-- title:
--   P2 M Global Theory Mean4 O Cover val At   6c5cf57344ff: P2 M Global Theory Mean4 O Cover val At   6c5cf57344ff
-- statement:
--   The P2 M Global Theory Mean4 O Cover val At   6c5cf57344ff construction uses the P2 M Global Theory Mean4 O Cover val At   6c5cf57344ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeModelInducesRootMetric.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeModelInducesRootMetric.lean#L35-L39

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEqStatement
import Definitions.hex_a0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNegStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)

theorem P2M_GlobalTheory_Mean4O_Cover_valAt___6c5cf57344ff {K : Type} [Field K] (z : Sp K ⟶ V.G) {f : Y.Fn} (h : RegAt (V.π (below z)) f) :
    valAt z (V.φ f) = valAt (z ≫ V.π) f := by sorry

alias «GlobalTheory».«Mean4O».«Cover».«valAt_φ» := P2M_GlobalTheory_Mean4O_Cover_valAt___6c5cf57344ff
