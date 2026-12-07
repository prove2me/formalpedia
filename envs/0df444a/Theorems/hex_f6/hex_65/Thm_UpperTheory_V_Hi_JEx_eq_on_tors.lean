-- Prove2me | Theorems.hex_f6.hex_65.Thm_UpperTheory_V_Hi_JEx_eq_on_tors
-- name    : UpperTheory.V.Hi.JEx.eq_on_tors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:15:58.536036+00:00
-- url     : https://prove2.me/theorems/f665064d-7bbf-5a50-8a7e-ea5d9dbe7892
-- title:
--   JEx: eq on tors
-- statement:
--   The JEx construction uses the eq on tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/EqOnTors.lean#L173-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/EqOnTors.lean#L173-L209

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_8c.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilGroupDenseInGaloisGroup
import Definitions.hex_3b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootOfUnityFixedDvdWeilGroupDegreeStatement
import Definitions.hex_5f.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckePolynomialTorsion_EqOnTors
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.W (Plc)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.JEx
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {A : ValuationSubring Ω} {w : Plc F} (h : IsPlaceOver A w)
include h

theorem UpperTheory.V.Hi.JEx.eq_on_tors {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)] (ψ ψ' : Dec (F := F) A →* Rˣ)
    (hψ : Alg.AdicCont (IsLocalRing.maximalIdeal R) fun g => (ψ g : R))
    (hψ' : Alg.AdicCont (IsLocalRing.maximalIdeal R) fun g => (ψ' g : R))
    (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → ψ g = ψ' g) (g : Dec (F := F) A) (M : ℕ) (hM : 0 < M)
    (hg : g ^ M ∈ (commutator (Dec (F := F) A)).topologicalClosure) : ψ g = ψ' g := by sorry
