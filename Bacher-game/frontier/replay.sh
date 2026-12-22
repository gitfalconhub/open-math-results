#!/bin/sh
# Run with lake env sh /absolute/path/to/frontier/replay.sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
cd "$here"
for m in WordMoves VerifyBook Table TableProof UniqueExtension Rows AllSeeds PairWindow Doubles Scaling EvenRatio RatioBound RatioUnits RatioPass RatioInfinite RatioProgression RatioSequence RatioPrime DiagonalCRT OddRatio TwoRow BacherDefs BacherTriple Consecutive ScaleBlock Rigidity Reflect FourData FourCheck FourQuery FourPrime Strategy SharpDouble FourExact DoublePeriod Adjacency FullPeriod Anchor StartReduction LeastOddStart UniformMemory UniformStep Dilation DilationTest QuadMachine QuadRows UpperReduction LeastUpper EvenSeeds ShapeBits ShapeFour DilationCRT Pulse PulseData PulseCheck SixUniform SixBits SixSmall PeakData PeakSmall PeakProof SixOptimal DilationCounts PrimePairGraph UniversalPairs PairExtension Row12Defs MixedExtension Row12F Row12Moves Row12Rules Row12Base Row12Even Row12Odd Row12Period Row12All Row12Joint AlignedJoint Row12Chain FourTail FourMask FourSeed FourCollapse Row12Admission Row12First RayGap RayVisit RayGame EvenRay Row12SeventyTwo RayResidue RaySix RayExclusions Row12Scale RaySum RayMiddle MiddleRay Row12Sieve Row12Joint72 RaySymbolic RayLink RayShape RayFinal PairLimit ArityLimit ExtractLimit SeedPairs SeedBase SeedList SeedArc SeededLimit PrescribedSeed FiniteSupport RayWitness RayExact RayWitness19 RayClock19 RayLeast RayAdmission RaySharp GcdFrame GcdFresh GcdPatterns ChainLimit JointLimit JointCores DivisorLimit JointEvaluate JointTwelve JointFour JointClique IdempotentLimit ChainObstruction PairSeparation OddToggle OddAdjacent OddSteps OddMiddle OddWindow OddAdvance OddThree OddNeighbor OddNext OddGoodBase OddGoodLifts OddGood OddGoodPeriod OddGoodSeeds OddGoodRows OddGoodExamples OddGoodExact PairedMiss PairedRun PairEdge PairEdgeRun PairSymmetric PairAllRun OddGoodNext OddTrack OddTrackNext OddFamilyCount OddFamilyBase OddFamily OddFamilySharp OddExact OddLeast Carrier TwoFronts ScaledTests LeastPairSeeds LeastPairRows LeastPairPeriod LeastChoices LeastPair OffSeeds OffRows OffExact ScaledFloor ElevenSeeds ElevenRows ElevenCases ElevenLower OddBoundWalk OddBoundAdvance OddBoundNext OddBoundGood SharpSlice SharpFollow SharpCert SharpData SharpGame SharpConclusion PartialCycle SeventyData SeventyCheck SeventyExact SeventyScale PackedBits PackedCheck PackedSound PackedBuild PackedPlans JointData JointTripleTest JointPairTest JointSound JointGraph JointLogic JointCatalog JointFinal PhaseBase PhaseProof StrideWindow StrideProof PhaseData PhaseCheck StrideProgression StrideBuild StrideTest PhaseSmall PhaseExact PhaseCatalog PhaseLock SingleBook SingleRule SingleBuild SingleTable TripleSixteen TripleClass PairSixteen PowerSixteen SingleFrontier TripleConflict SixteenFamily TripleSupersets SixteenAll PatternMinimum PatternLink PatternData PatternTable PatternExact PatternUniform PatternScale CopyFactors CopyTower CopyEscape CopyPower CopyRough CopyWindow CopyTest CopyApplications ExtensionExamples ExtensionBounds LocalWindow LocalBuild PairRecovery PairData PairExceptions PairHorizon RayParity RayProjection RayPeriod RaySymmetry RayChoices RayBarrier RayBridge
do
    case "$m" in
        Scaling) src="../seven-obstruction/$m.lean" ;;
        BacherDefs|BacherTriple) src="../lean/$m.lean" ;;
        WordMoves|VerifyBook|Table|TableProof|UniqueExtension|Rows|AllSeeds|PairWindow|Doubles|Consecutive|ScaleBlock) src="../next/$m.lean" ;;
        SixBits|SixSmall) src="../triple36/$m.lean" ;;
        *) src="$m.lean" ;;
    esac
    lean -j1 -DwarningAsError=true -o "$build/$m.olean" "$src"
done
