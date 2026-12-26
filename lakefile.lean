import Lake
open Lake DSL

package PowerMajorization

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib PowerMajorization where
  roots := #[`PowerMajorization, `PowerMajorization.AtomLaws, `PowerMajorization.Audit, `PowerMajorization.BinaryOrder, `PowerMajorization.Boundary, `PowerMajorization.ClosureLimit, `PowerMajorization.ClosureMain, `PowerMajorization.ClosureMix, `PowerMajorization.ClosurePower, `PowerMajorization.ClosureStrict, `PowerMajorization.Core, `PowerMajorization.Distribution, `PowerMajorization.EdgeAbsorb, `PowerMajorization.EdgeGrowth, `PowerMajorization.EdgeMain, `PowerMajorization.EdgePath, `PowerMajorization.EdgeProbe, `PowerMajorization.EdgeShift, `PowerMajorization.Endpoints, `PowerMajorization.Extreme, `PowerMajorization.Labels, `PowerMajorization.MixChannels, `PowerMajorization.MixConvex, `PowerMajorization.MixMain, `PowerMajorization.MixSteps, `PowerMajorization.MixTable, `PowerMajorization.MixWeights, `PowerMajorization.OrderAtoms, `PowerMajorization.OrderBlackwell, `PowerMajorization.OrderDescending, `PowerMajorization.OrderDifference, `PowerMajorization.OrderEncoding, `PowerMajorization.OrderInterpolation, `PowerMajorization.OrderMembership, `PowerMajorization.OrderSeparation, `PowerMajorization.OrderStrict, `PowerMajorization.OrderTangent, `PowerMajorization.OrderTests, `PowerMajorization.OrderVector, `PowerMajorization.Repair, `PowerMajorization.Results, `PowerMajorization.TiltLower, `PowerMajorization.TiltMass, `PowerMajorization.TiltMiddle, `PowerMajorization.TiltPut, `PowerMajorization.TiltRate]
