-- Prove2me | Theorems.hex_fa.hex_bc.Thm_OAI_Solenoidal_Computing_rat_inv
-- name    : OAI.Solenoidal.Computing.rat_inv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T01:53:07.020984+00:00
-- url     : https://prove2.me/theorems/fabce0ca-e620-4b0a-bf27-9f37accbd27b
-- title:
--   Inversion of rational numbers is primitive recursive
-- statement:
--   Primitive recursion is taken in the sense of encodable types: a function between types with fixed encodings into $\mathbb{N}$ is *primitive recursive* if, read through the encodings, it becomes a primitive recursive function on natural numbers (Mathlib's notion `Primrec`). A rational number $q$ is encoded through its reduced representation $q=a/b$ with $a\in\mathbb{Z}$, $b\in\mathbb{N}$, $b>0$ and $\gcd(|a|,b)=1$, i.e. through the pair $(a,b)$, which gives the same codes as Mathlib's standard encoding of $\mathbb{Q}$.
--
--   **Theorem.** The map
--
--   $$
--   \mathbb{Q}\to\mathbb{Q},\qquad q\mapsto q^{-1}\quad(\text{with } 0^{-1}=0),
--   $$
--
--   is primitive recursive.
--
--   This completes the field operations on $\mathbb{Q}$ needed for the rational interval arithmetic (for instance the clamped inversion of rational balls) by which the forcing field and its derivatives are approximated by one fixed algorithm.
--
--   **Formalization Note** The statement is `Primrec (fun q : ℚ => q⁻¹)`; in Lean the inverse of $0$ is $0$. The `Primcodable ℚ` instance is constructed in the same file by transporting the subtype of reduced pairs (positive denominator, coprime to the numerator) along the bijection $q\mapsto(\mathrm{num}\,q,\mathrm{den}\,q)$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MathematicalPhysics/SheetFlows/Computing.lean#L236-L248

import Mathlib
import Definitions.hex_2f.hex_42.Def_SolenoidalSheetPrograms
import Definitions.hex_d0.hex_7b.Def_OAI_MathematicalPhysics_SheetFlows_DirectForce
import Definitions.hex_bf.hex_fe.Def_OAI_MathematicalPhysics_SheetFlows_Profiles
import Definitions.hex_1d.hex_34.Def_OAI_MathematicalPhysics_SheetFlows_Clocks
import Definitions.hex_88.hex_10.Def_OAI_MathematicalPhysics_SheetFlows_Differential
import Definitions.hex_23.hex_87.Def_OAI_MathematicalPhysics_SheetFlows_ScheduledForce
import Definitions.hex_41.hex_b8.Def_OAI_MathematicalPhysics_SheetFlows_ClassicalRegularity
import Definitions.hex_c2.hex_ed.Def_OAI_MathematicalPhysics_SheetFlows_EnergyIdentities
import Definitions.hex_96.hex_f6.Def_OAI_MathematicalPhysics_SheetFlows_RectangleGeometry
import Definitions.hex_08.hex_91.Def_OAI_MathematicalPhysics_SheetFlows_Trajectories
import Definitions.hex_76.hex_e5.Def_OAI_MathematicalPhysics_SheetFlows_Pulses
import Definitions.hex_83.hex_16.Def_OAI_MathematicalPhysics_SheetFlows_Localization
import Definitions.hex_d6.hex_78.Def_OAI_MathematicalPhysics_SheetFlows_ShearCore
import Definitions.hex_7a.hex_01.Def_OAI_MathematicalPhysics_SheetFlows_Routing
import Definitions.hex_cc.hex_23.Def_OAI_MathematicalPhysics_SheetFlows_JetCalculus
import Definitions.hex_55.hex_61.Def_OAI_MathematicalPhysics_SheetFlows_JetProfiles
import Definitions.hex_ca.hex_d3.Def_OAI_MathematicalPhysics_SheetFlows_BoxJets
import Definitions.hex_46.hex_59.Def_OAI_MathematicalPhysics_SheetFlows_RationalFormula
import Definitions.hex_e4.hex_8c.Def_OAI_MathematicalPhysics_SheetFlows_FormulaProfiles
import Definitions.hex_93.hex_00.Def_OAI_MathematicalPhysics_SheetFlows_RationalBalls
import Definitions.hex_ba.hex_08.Def_OAI_MathematicalPhysics_SheetFlows_Computing

open OAI OAI.Solenoidal OAI.Solenoidal.Computing
open Encodable

theorem OAI.Solenoidal.Computing.rat_inv : Primrec (fun q : ℚ => q⁻¹) := by sorry
