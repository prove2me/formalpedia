-- Prove2me | Theorems.hex_e3.hex_c6.Thm_GroundTheory_Global_charArtinConductor_extendByZero
-- name    : GroundTheory.Global.charArtinConductor_extendByZero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:27:51.258418+00:00
-- url     : https://prove2.me/theorems/e3c66db1-a730-539c-9aff-e581e3f5b0fd
-- title:
--   Global: char Artin Conductor extend By Zero
-- statement:
--   The Global construction uses the char Artin Conductor extend By Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L189-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInduction.lean#L189-L205

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_f1.hex_da.Def_GroundTheory_GlobalFields_Artin_GammaInduction
import Definitions.hex_88.hex_af.Def_GroundTheory_GlobalFields_Artin_Places
import Definitions.hex_a7.hex_17.Def_GroundTheory_GlobalFields_Artin_RelativeDiscriminantLocal
import Definitions.hex_02.hex_91.Def_GroundTheory_GlobalFields_Artin_PlacesFrobenius
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module IntermediateField
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
open Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
  (u : HeightOneSpectrum (𝓞 (fixedField H))) (w : HeightOneSpectrum (𝓞 L))
variable [u.asIdeal.LiesOver v.asIdeal] [w.asIdeal.LiesOver u.asIdeal] [w.asIdeal.LiesOver v.asIdeal]
attribute [local instance] isScalarTower_adicCompletion

theorem GroundTheory.Global.charArtinConductor_extendByZero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/fixedField H) V) :
    charArtinConductor (v.adicCompletion K) (w.adicCompletion L)
        (fun T ↦ extendByZero H (charOnSubgroup H ρ) (localToGlobal v w T)) =
      (Nat.card Gal(w.adicCompletion L/v.adicCompletion K) : ℂ)⁻¹ *
        Nat.card Gal(w.adicCompletion L/u.adicCompletion (fixedField H)) *
        (residueDegree (v.adicCompletion K) (u.adicCompletion (fixedField H)) *
          ((differentExponent (v.adicCompletion K) (u.adicCompletion (fixedField H)) *
            finrank ℂ V + artinExponent u ρ : ℕ) : ℂ)) := by sorry
