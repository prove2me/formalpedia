-- Prove2me | Theorems.hex_ed.hex_54.Thm_UpperTheory_V_Sd_algCyc
-- name    : UpperTheory.V.Sd.algCyc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:29:36.258474+00:00
-- url     : https://prove2.me/theorems/ed543e0e-7763-50ac-95ee-84a04086313d
-- title:
--   Sd: alg Cyc
-- statement:
--   The Sd construction uses the alg Cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/AlgCyc.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/AlgCyc.lean#L49-L55

import Definitions.hex_3b.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShapeFacts
import Definitions.hex_c1.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAlgebraicHeckeCharCyclotomic
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinReciprocityMapUnique
import Definitions.hex_d4.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_AlgCyc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Sd

theorem UpperTheory.V.Sd.algCyc :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Sd.AlgCyc := by sorry
