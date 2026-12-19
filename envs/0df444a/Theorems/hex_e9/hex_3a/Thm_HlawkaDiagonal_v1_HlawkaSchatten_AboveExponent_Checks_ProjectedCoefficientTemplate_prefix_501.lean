-- Prove2me | Theorems.hex_e9.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_prefix_501
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.prefix_501
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T11:20:04.298575+00:00
-- url     : https://prove2.me/theorems/e93a117b-e38e-5609-9703-79aed569c742
-- title:
--   prefix_501
-- statement:
--   The unchanged original evaluation prefix theorem; a bounded source-proof chunk.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/ProjectedCoefficientEvaluationBlock26V2.lean; Git blob d5be7399d264e02cf57c09166390d4b35c686b87; source SHA-256 b6c590c3b827a9dac92f3d7227613a02c33514eda71a891b89f701c5aa5f7a6f; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations; mechanical namespace/import port only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_d0.hex_83.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointNormalizedValues541
import Definitions.hex_e8.hex_c8.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ProjectedCoefficientTemplate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_9e.hex_41.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_ProjectedCoefficientTemplate_prefix_481
import Theorems.hex_af.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_SourceTemplate_source_evalGraph_append

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate.prefix_501 (B : Fin 503 → RatBounds) (thetaQ : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ).take 501) = some [(EndpointNormalizedModel541.v0 p tau mu), (EndpointNormalizedModel541.v1 p tau mu), (EndpointNormalizedModel541.v2 p tau mu), (EndpointNormalizedModel541.v3 p tau mu), (EndpointNormalizedModel541.v4 p tau mu), (EndpointNormalizedModel541.v5 p tau mu), (EndpointNormalizedModel541.v6 p tau mu), (EndpointNormalizedModel541.v7 p tau mu), (EndpointNormalizedModel541.v8 p tau mu), (EndpointNormalizedModel541.v9 p tau mu), (EndpointNormalizedModel541.v10 p tau mu), (EndpointNormalizedModel541.v11 p tau mu), (EndpointNormalizedModel541.v12 p tau mu), (EndpointNormalizedModel541.v13 p tau mu), (EndpointNormalizedModel541.v14 p tau mu), (EndpointNormalizedModel541.v15 p tau mu), (EndpointNormalizedModel541.v16 p tau mu), (EndpointNormalizedModel541.v17 p tau mu), (EndpointNormalizedModel541.v18 p tau mu), (EndpointNormalizedModel541.v19 p tau mu), (EndpointNormalizedModel541.v20 p tau mu), (EndpointNormalizedModel541.v21 p tau mu), (EndpointNormalizedModel541.v22 p tau mu), (EndpointNormalizedModel541.v23 p tau mu), (EndpointNormalizedModel541.v24 p tau mu), (EndpointNormalizedModel541.v25 p tau mu), (EndpointNormalizedModel541.v26 p tau mu), (EndpointNormalizedModel541.v27 p tau mu), (EndpointNormalizedModel541.v28 p tau mu), (EndpointNormalizedModel541.v29 p tau mu), (EndpointNormalizedModel541.v30 p tau mu), (EndpointNormalizedModel541.v31 p tau mu), (EndpointNormalizedModel541.v32 p tau mu), (EndpointNormalizedModel541.v33 p tau mu), (EndpointNormalizedModel541.v34 p tau mu), (EndpointNormalizedModel541.v35 p tau mu), (EndpointNormalizedModel541.v36 p tau mu), (EndpointNormalizedModel541.v37 p tau mu), (EndpointNormalizedModel541.v38 p tau mu), (EndpointNormalizedModel541.v39 p tau mu), (EndpointNormalizedModel541.v40 p tau mu), (EndpointNormalizedModel541.v41 p tau mu), (EndpointNormalizedModel541.v42 p tau mu), (EndpointNormalizedModel541.v43 p tau mu), (EndpointNormalizedModel541.v44 p tau mu), (EndpointNormalizedModel541.v45 p tau mu), (EndpointNormalizedModel541.v46 p tau mu), (EndpointNormalizedModel541.v47 p tau mu), (EndpointNormalizedModel541.v48 p tau mu), (EndpointNormalizedModel541.v49 p tau mu), (EndpointNormalizedModel541.v50 p tau mu), (EndpointNormalizedModel541.v51 p tau mu), (EndpointNormalizedModel541.v52 p tau mu), (EndpointNormalizedModel541.v53 p tau mu), (EndpointNormalizedModel541.v54 p tau mu), (EndpointNormalizedModel541.v55 p tau mu), (EndpointNormalizedModel541.v56 p tau mu), (EndpointNormalizedModel541.v57 p tau mu), (EndpointNormalizedModel541.v58 p tau mu), (EndpointNormalizedModel541.v59 p tau mu), (EndpointNormalizedModel541.v60 p tau mu), (EndpointNormalizedModel541.v61 p tau mu), (EndpointNormalizedModel541.v62 p tau mu), (EndpointNormalizedModel541.v63 p tau mu), (EndpointNormalizedModel541.v64 p tau mu), (EndpointNormalizedModel541.v65 p tau mu), (EndpointNormalizedModel541.v66 p tau mu), (EndpointNormalizedModel541.v67 p tau mu), (EndpointNormalizedModel541.v68 p tau mu), (EndpointNormalizedModel541.v69 p tau mu), (EndpointNormalizedModel541.v70 p tau mu), (EndpointNormalizedModel541.v71 p tau mu), (EndpointNormalizedModel541.v72 p tau mu), (EndpointNormalizedModel541.v73 p tau mu), (EndpointNormalizedModel541.v74 p tau mu), (EndpointNormalizedModel541.v75 p tau mu), (EndpointNormalizedModel541.v76 p tau mu), (EndpointNormalizedModel541.v77 p tau mu), (EndpointNormalizedModel541.v78 p tau mu), (EndpointNormalizedModel541.v79 p tau mu), (EndpointNormalizedModel541.v80 p tau mu), (EndpointNormalizedModel541.v81 p tau mu), (EndpointNormalizedModel541.v82 p tau mu), (EndpointNormalizedModel541.v83 p tau mu), (EndpointNormalizedModel541.v84 p tau mu), (EndpointNormalizedModel541.v85 p tau mu), (EndpointNormalizedModel541.v86 p tau mu), (EndpointNormalizedModel541.v87 p tau mu), (EndpointNormalizedModel541.v88 p tau mu), (EndpointNormalizedModel541.v89 p tau mu), (EndpointNormalizedModel541.v90 p tau mu), (EndpointNormalizedModel541.v91 p tau mu), (EndpointNormalizedModel541.v92 p tau mu), (EndpointNormalizedModel541.v93 p tau mu), (EndpointNormalizedModel541.v94 p tau mu), (EndpointNormalizedModel541.v95 p tau mu), (EndpointNormalizedModel541.v96 p tau mu), (EndpointNormalizedModel541.v97 p tau mu), (EndpointNormalizedModel541.v98 p tau mu), (EndpointNormalizedModel541.v99 p tau mu), (EndpointNormalizedModel541.v100 p tau mu), (EndpointNormalizedModel541.v101 p tau mu), (EndpointNormalizedModel541.v102 p tau mu), (v103 B thetaQ p tau mu), (v104 B thetaQ p tau mu), (v105 B thetaQ p tau mu), (v106 B thetaQ p tau mu), (v107 B thetaQ p tau mu), (v108 B thetaQ p tau mu), (v109 B thetaQ p tau mu), (v110 B thetaQ p tau mu), (v111 B thetaQ p tau mu), (v112 B thetaQ p tau mu), (v113 B thetaQ p tau mu), (v114 B thetaQ p tau mu), (v115 B thetaQ p tau mu), (v116 B thetaQ p tau mu), (v117 B thetaQ p tau mu), (v118 B thetaQ p tau mu), (v119 B thetaQ p tau mu), (v120 B thetaQ p tau mu), (v121 B thetaQ p tau mu), (v122 B thetaQ p tau mu), (v123 B thetaQ p tau mu), (v124 B thetaQ p tau mu), (v125 B thetaQ p tau mu), (v126 B thetaQ p tau mu), (v127 B thetaQ p tau mu), (v128 B thetaQ p tau mu), (v129 B thetaQ p tau mu), (v130 B thetaQ p tau mu), (v131 B thetaQ p tau mu), (v132 B thetaQ p tau mu), (v133 B thetaQ p tau mu), (v134 B thetaQ p tau mu), (v135 B thetaQ p tau mu), (v136 B thetaQ p tau mu), (v137 B thetaQ p tau mu), (v138 B thetaQ p tau mu), (v139 B thetaQ p tau mu), (v140 B thetaQ p tau mu), (v141 B thetaQ p tau mu), (v142 B thetaQ p tau mu), (v143 B thetaQ p tau mu), (v144 B thetaQ p tau mu), (v145 B thetaQ p tau mu), (v146 B thetaQ p tau mu), (v147 B thetaQ p tau mu), (v148 B thetaQ p tau mu), (v149 B thetaQ p tau mu), (v150 B thetaQ p tau mu), (v151 B thetaQ p tau mu), (v152 B thetaQ p tau mu), (v153 B thetaQ p tau mu), (v154 B thetaQ p tau mu), (v155 B thetaQ p tau mu), (v156 B thetaQ p tau mu), (v157 B thetaQ p tau mu), (v158 B thetaQ p tau mu), (v159 B thetaQ p tau mu), (v160 B thetaQ p tau mu), (v161 B thetaQ p tau mu), (v162 B thetaQ p tau mu), (v163 B thetaQ p tau mu), (v164 B thetaQ p tau mu), (v165 B thetaQ p tau mu), (v166 B thetaQ p tau mu), (v167 B thetaQ p tau mu), (v168 B thetaQ p tau mu), (v169 B thetaQ p tau mu), (v170 B thetaQ p tau mu), (v171 B thetaQ p tau mu), (v172 B thetaQ p tau mu), (v173 B thetaQ p tau mu), (v174 B thetaQ p tau mu), (v175 B thetaQ p tau mu), (v176 B thetaQ p tau mu), (v177 B thetaQ p tau mu), (v178 B thetaQ p tau mu), (v179 B thetaQ p tau mu), (v180 B thetaQ p tau mu), (v181 B thetaQ p tau mu), (v182 B thetaQ p tau mu), (v183 B thetaQ p tau mu), (v184 B thetaQ p tau mu), (v185 B thetaQ p tau mu), (v186 B thetaQ p tau mu), (v187 B thetaQ p tau mu), (v188 B thetaQ p tau mu), (v189 B thetaQ p tau mu), (v190 B thetaQ p tau mu), (v191 B thetaQ p tau mu), (v192 B thetaQ p tau mu), (v193 B thetaQ p tau mu), (v194 B thetaQ p tau mu), (v195 B thetaQ p tau mu), (v196 B thetaQ p tau mu), (v197 B thetaQ p tau mu), (v198 B thetaQ p tau mu), (v199 B thetaQ p tau mu), (v200 B thetaQ p tau mu), (v201 B thetaQ p tau mu), (v202 B thetaQ p tau mu), (v203 B thetaQ p tau mu), (v204 B thetaQ p tau mu), (v205 B thetaQ p tau mu), (v206 B thetaQ p tau mu), (v207 B thetaQ p tau mu), (v208 B thetaQ p tau mu), (v209 B thetaQ p tau mu), (v210 B thetaQ p tau mu), (v211 B thetaQ p tau mu), (v212 B thetaQ p tau mu), (v213 B thetaQ p tau mu), (v214 B thetaQ p tau mu), (v215 B thetaQ p tau mu), (v216 B thetaQ p tau mu), (v217 B thetaQ p tau mu), (v218 B thetaQ p tau mu), (v219 B thetaQ p tau mu), (v220 B thetaQ p tau mu), (v221 B thetaQ p tau mu), (v222 B thetaQ p tau mu), (v223 B thetaQ p tau mu), (v224 B thetaQ p tau mu), (v225 B thetaQ p tau mu), (v226 B thetaQ p tau mu), (v227 B thetaQ p tau mu), (v228 B thetaQ p tau mu), (v229 B thetaQ p tau mu), (v230 B thetaQ p tau mu), (v231 B thetaQ p tau mu), (v232 B thetaQ p tau mu), (v233 B thetaQ p tau mu), (v234 B thetaQ p tau mu), (v235 B thetaQ p tau mu), (v236 B thetaQ p tau mu), (v237 B thetaQ p tau mu), (v238 B thetaQ p tau mu), (v239 B thetaQ p tau mu), (v240 B thetaQ p tau mu), (v241 B thetaQ p tau mu), (v242 B thetaQ p tau mu), (v243 B thetaQ p tau mu), (v244 B thetaQ p tau mu), (v245 B thetaQ p tau mu), (v246 B thetaQ p tau mu), (v247 B thetaQ p tau mu), (v248 B thetaQ p tau mu), (v249 B thetaQ p tau mu), (v250 B thetaQ p tau mu), (v251 B thetaQ p tau mu), (v252 B thetaQ p tau mu), (v253 B thetaQ p tau mu), (v254 B thetaQ p tau mu), (v255 B thetaQ p tau mu), (v256 B thetaQ p tau mu), (v257 B thetaQ p tau mu), (v258 B thetaQ p tau mu), (v259 B thetaQ p tau mu), (v260 B thetaQ p tau mu), (v261 B thetaQ p tau mu), (v262 B thetaQ p tau mu), (v263 B thetaQ p tau mu), (v264 B thetaQ p tau mu), (v265 B thetaQ p tau mu), (v266 B thetaQ p tau mu), (v267 B thetaQ p tau mu), (v268 B thetaQ p tau mu), (v269 B thetaQ p tau mu), (v270 B thetaQ p tau mu), (v271 B thetaQ p tau mu), (v272 B thetaQ p tau mu), (v273 B thetaQ p tau mu), (v274 B thetaQ p tau mu), (v275 B thetaQ p tau mu), (v276 B thetaQ p tau mu), (v277 B thetaQ p tau mu), (v278 B thetaQ p tau mu), (v279 B thetaQ p tau mu), (v280 B thetaQ p tau mu), (v281 B thetaQ p tau mu), (v282 B thetaQ p tau mu), (v283 B thetaQ p tau mu), (v284 B thetaQ p tau mu), (v285 B thetaQ p tau mu), (v286 B thetaQ p tau mu), (v287 B thetaQ p tau mu), (v288 B thetaQ p tau mu), (v289 B thetaQ p tau mu), (v290 B thetaQ p tau mu), (v291 B thetaQ p tau mu), (v292 B thetaQ p tau mu), (v293 B thetaQ p tau mu), (v294 B thetaQ p tau mu), (v295 B thetaQ p tau mu), (v296 B thetaQ p tau mu), (v297 B thetaQ p tau mu), (v298 B thetaQ p tau mu), (v299 B thetaQ p tau mu), (v300 B thetaQ p tau mu), (v301 B thetaQ p tau mu), (v302 B thetaQ p tau mu), (v303 B thetaQ p tau mu), (v304 B thetaQ p tau mu), (v305 B thetaQ p tau mu), (v306 B thetaQ p tau mu), (v307 B thetaQ p tau mu), (v308 B thetaQ p tau mu), (v309 B thetaQ p tau mu), (v310 B thetaQ p tau mu), (v311 B thetaQ p tau mu), (v312 B thetaQ p tau mu), (v313 B thetaQ p tau mu), (v314 B thetaQ p tau mu), (v315 B thetaQ p tau mu), (v316 B thetaQ p tau mu), (v317 B thetaQ p tau mu), (v318 B thetaQ p tau mu), (v319 B thetaQ p tau mu), (v320 B thetaQ p tau mu), (v321 B thetaQ p tau mu), (v322 B thetaQ p tau mu), (v323 B thetaQ p tau mu), (v324 B thetaQ p tau mu), (v325 B thetaQ p tau mu), (v326 B thetaQ p tau mu), (v327 B thetaQ p tau mu), (v328 B thetaQ p tau mu), (v329 B thetaQ p tau mu), (v330 B thetaQ p tau mu), (v331 B thetaQ p tau mu), (v332 B thetaQ p tau mu), (v333 B thetaQ p tau mu), (v334 B thetaQ p tau mu), (v335 B thetaQ p tau mu), (v336 B thetaQ p tau mu), (v337 B thetaQ p tau mu), (v338 B thetaQ p tau mu), (v339 B thetaQ p tau mu), (v340 B thetaQ p tau mu), (v341 B thetaQ p tau mu), (v342 B thetaQ p tau mu), (v343 B thetaQ p tau mu), (v344 B thetaQ p tau mu), (v345 B thetaQ p tau mu), (v346 B thetaQ p tau mu), (v347 B thetaQ p tau mu), (v348 B thetaQ p tau mu), (v349 B thetaQ p tau mu), (v350 B thetaQ p tau mu), (v351 B thetaQ p tau mu), (v352 B thetaQ p tau mu), (v353 B thetaQ p tau mu), (v354 B thetaQ p tau mu), (v355 B thetaQ p tau mu), (v356 B thetaQ p tau mu), (v357 B thetaQ p tau mu), (v358 B thetaQ p tau mu), (v359 B thetaQ p tau mu), (v360 B thetaQ p tau mu), (v361 B thetaQ p tau mu), (v362 B thetaQ p tau mu), (v363 B thetaQ p tau mu), (v364 B thetaQ p tau mu), (v365 B thetaQ p tau mu), (v366 B thetaQ p tau mu), (v367 B thetaQ p tau mu), (v368 B thetaQ p tau mu), (v369 B thetaQ p tau mu), (v370 B thetaQ p tau mu), (v371 B thetaQ p tau mu), (v372 B thetaQ p tau mu), (v373 B thetaQ p tau mu), (v374 B thetaQ p tau mu), (v375 B thetaQ p tau mu), (v376 B thetaQ p tau mu), (v377 B thetaQ p tau mu), (v378 B thetaQ p tau mu), (v379 B thetaQ p tau mu), (v380 B thetaQ p tau mu), (v381 B thetaQ p tau mu), (v382 B thetaQ p tau mu), (v383 B thetaQ p tau mu), (v384 B thetaQ p tau mu), (v385 B thetaQ p tau mu), (v386 B thetaQ p tau mu), (v387 B thetaQ p tau mu), (v388 B thetaQ p tau mu), (v389 B thetaQ p tau mu), (v390 B thetaQ p tau mu), (v391 B thetaQ p tau mu), (v392 B thetaQ p tau mu), (v393 B thetaQ p tau mu), (v394 B thetaQ p tau mu), (v395 B thetaQ p tau mu), (v396 B thetaQ p tau mu), (v397 B thetaQ p tau mu), (v398 B thetaQ p tau mu), (v399 B thetaQ p tau mu), (v400 B thetaQ p tau mu), (v401 B thetaQ p tau mu), (v402 B thetaQ p tau mu), (v403 B thetaQ p tau mu), (v404 B thetaQ p tau mu), (v405 B thetaQ p tau mu), (v406 B thetaQ p tau mu), (v407 B thetaQ p tau mu), (v408 B thetaQ p tau mu), (v409 B thetaQ p tau mu), (v410 B thetaQ p tau mu), (v411 B thetaQ p tau mu), (v412 B thetaQ p tau mu), (v413 B thetaQ p tau mu), (v414 B thetaQ p tau mu), (v415 B thetaQ p tau mu), (v416 B thetaQ p tau mu), (v417 B thetaQ p tau mu), (v418 B thetaQ p tau mu), (v419 B thetaQ p tau mu), (v420 B thetaQ p tau mu), (v421 B thetaQ p tau mu), (v422 B thetaQ p tau mu), (v423 B thetaQ p tau mu), (v424 B thetaQ p tau mu), (v425 B thetaQ p tau mu), (v426 B thetaQ p tau mu), (v427 B thetaQ p tau mu), (v428 B thetaQ p tau mu), (v429 B thetaQ p tau mu), (v430 B thetaQ p tau mu), (v431 B thetaQ p tau mu), (v432 B thetaQ p tau mu), (v433 B thetaQ p tau mu), (v434 B thetaQ p tau mu), (v435 B thetaQ p tau mu), (v436 B thetaQ p tau mu), (v437 B thetaQ p tau mu), (v438 B thetaQ p tau mu), (v439 B thetaQ p tau mu), (v440 B thetaQ p tau mu), (v441 B thetaQ p tau mu), (v442 B thetaQ p tau mu), (v443 B thetaQ p tau mu), (v444 B thetaQ p tau mu), (v445 B thetaQ p tau mu), (v446 B thetaQ p tau mu), (v447 B thetaQ p tau mu), (v448 B thetaQ p tau mu), (v449 B thetaQ p tau mu), (v450 B thetaQ p tau mu), (v451 B thetaQ p tau mu), (v452 B thetaQ p tau mu), (v453 B thetaQ p tau mu), (v454 B thetaQ p tau mu), (v455 B thetaQ p tau mu), (v456 B thetaQ p tau mu), (v457 B thetaQ p tau mu), (v458 B thetaQ p tau mu), (v459 B thetaQ p tau mu), (v460 B thetaQ p tau mu), (v461 B thetaQ p tau mu), (v462 B thetaQ p tau mu), (v463 B thetaQ p tau mu), (v464 B thetaQ p tau mu), (v465 B thetaQ p tau mu), (v466 B thetaQ p tau mu), (v467 B thetaQ p tau mu), (v468 B thetaQ p tau mu), (v469 B thetaQ p tau mu), (v470 B thetaQ p tau mu), (v471 B thetaQ p tau mu), (v472 B thetaQ p tau mu), (v473 B thetaQ p tau mu), (v474 B thetaQ p tau mu), (v475 B thetaQ p tau mu), (v476 B thetaQ p tau mu), (v477 B thetaQ p tau mu), (v478 B thetaQ p tau mu), (v479 B thetaQ p tau mu), (v480 B thetaQ p tau mu), (v481 B thetaQ p tau mu), (v482 B thetaQ p tau mu), (v483 B thetaQ p tau mu), (v484 B thetaQ p tau mu), (v485 B thetaQ p tau mu), (v486 B thetaQ p tau mu), (v487 B thetaQ p tau mu), (v488 B thetaQ p tau mu), (v489 B thetaQ p tau mu), (v490 B thetaQ p tau mu), (v491 B thetaQ p tau mu), (v492 B thetaQ p tau mu), (v493 B thetaQ p tau mu), (v494 B thetaQ p tau mu), (v495 B thetaQ p tau mu), (v496 B thetaQ p tau mu), (v497 B thetaQ p tau mu), (v498 B thetaQ p tau mu), (v499 B thetaQ p tau mu), (v500 B thetaQ p tau mu)] := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
