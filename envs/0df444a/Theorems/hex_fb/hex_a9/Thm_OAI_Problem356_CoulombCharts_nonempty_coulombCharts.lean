-- Prove2me | Theorems.hex_fb.hex_a9.Thm_OAI_Problem356_CoulombCharts_nonempty_coulombCharts
-- name    : OAI.Problem356.CoulombCharts.nonempty_coulombCharts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T20:10:44.024081+00:00
-- url     : https://prove2.me/theorems/fba9c7e5-6e2f-4924-93ac-a09759efe554
-- title:
--   Local Coulomb branches exist at every axis reference triple
-- statement:
--   Let $\phi(x)=|x|^{-1}$ on a real inner product space $E$, $K\in\mathbb{R}$ and $|a|=1$. The stationarity map of the regularized local problem is $G(p,(z,w))=\bigl(\nabla\phi(z-p)+\nabla\phi(z-w)+Kz,\ -\nabla\phi(z-w)-\nabla\phi(p-w)-\frac54a+K(w+a)\bigr)$, with reference point $(p,(z,w))=(a,(0,-a))$. Take $K=20$ and $a=e_k$ a unit axis vector. Then analytic stationary charts exist for $G$ at
--   $$
--   (p,(z,w))=(e_k,(0,-e_k)) .
--   $$
--
--   So near the reference triple $(e_k,0,-e_k)$, the stationary configurations form a branch parametrized by the outer point, whose central and opposite coordinates are analytic local diffeomorphisms.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/CoulombTransport/CoulombCharts.lean#L69-L84

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit
import Definitions.hex_ff.hex_6d.Def_OAI_Analysis_CoulombTransport_HessianCLM
import Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
import Definitions.hex_3c.hex_86.Def_OAI_Analysis_CoulombTransport_StationaryEquation
import Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix

open OAI OAI.Problem356
open scoped ContDiff
open CoulombCalculus GeometryJets LocalImplicit

theorem OAI.Problem356.CoulombCharts.nonempty_coulombCharts (k : Fin 3) :
    Nonempty (AnalyticStationaryCharts
      (stationaryEquation 20 (axisVector k)) (axisVector k) (0, -axisVector k)) := by sorry
