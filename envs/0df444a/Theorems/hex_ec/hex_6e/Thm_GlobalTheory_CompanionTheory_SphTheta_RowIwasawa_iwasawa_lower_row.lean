-- Prove2me | Theorems.hex_ec.hex_6e.Thm_GlobalTheory_CompanionTheory_SphTheta_RowIwasawa_iwasawa_lower_row
-- name    : GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.iwasawa_lower_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:42.96532+00:00
-- url     : https://prove2.me/theorems/ec6e1278-4463-5c58-bc8c-270fac4ace5c
-- title:
--   Row Iwasawa: iwasawa lower row
-- statement:
--   The Row Iwasawa construction uses the iwasawa lower row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEntryLeMRow.lean#L145-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusEntryLeMRow.lean#L145-L148

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.RowIwasawa

theorem GlobalTheory.CompanionTheory.SphTheta.RowIwasawa.iwasawa_lower_row : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F], ∀ (g k : GL (Fin 2) F), k ∈ GLnLocal.integralGL F 2 → mRow g ≠ 0 ∧ modulus ((g * k).val).det = modulus (g.val).det ∧ modulus (mRow (g * k)) = modulus (mRow g) ∧ (modulus (g.val).det ≤ modulus (mRow g) ^ 2 → xRow (g * k) - xRow g ∈ 𝒪[F]) := by sorry
