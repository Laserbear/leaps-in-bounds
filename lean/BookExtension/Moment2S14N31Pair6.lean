import BookExtension.Intervals
import BookExtension.Moment2S14N31Pair6Part0
import BookExtension.Moment2S14N31Pair6Part1
import BookExtension.Moment2S14N31Pair6Part2
import BookExtension.Moment2S14N31Pair6Part3
import BookExtension.Moment2S14N31Pair6Part4
import BookExtension.Moment2S14N31Pair6Part5
import BookExtension.Moment2S14N31Pair6Part6
import BookExtension.Moment2S14N31Pair6Part7
import BookExtension.Moment2S14N31Pair6Part8
import BookExtension.Moment2S14N31Pair6Part9
import BookExtension.Moment2S14N31Pair6Part10
import BookExtension.Moment2S14N31Pair6Part11
import BookExtension.Moment2S14N31Pair6Part12
import BookExtension.Moment2S14N31Pair6Part13
import BookExtension.Moment2S14N31Pair6Part14
import BookExtension.Moment2S14N31Pair6Part15
import BookExtension.Moment2S14N31Pair6Part16
import BookExtension.Moment2S14N31Pair6Part17
import BookExtension.Moment2S14N31Pair6Part18
import BookExtension.Moment2S14N31Pair6Part19
import BookExtension.Moment2S14N31Pair6Part20
import BookExtension.Moment2S14N31Pair6Part21
import BookExtension.Moment2S14N31Pair6Part22
import BookExtension.Moment2S14N31Pair6Part23
import BookExtension.Moment2S14N31Pair6Part24
import BookExtension.Moment2S14N31Pair6Part25
import BookExtension.Moment2S14N31Pair6Part26
import BookExtension.Moment2S14N31Pair6Part27
import BookExtension.Moment2S14N31Pair6Part28
import BookExtension.Moment2S14N31Pair6Part29
import BookExtension.Moment2S14N31Pair6Part30
import BookExtension.Moment2S14N31Pair6Part31
import BookExtension.Moment2S14N31Pair6Part32
import BookExtension.Moment2S14N31Pair6Part33
import BookExtension.Moment2S14N31Pair6Part34

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

private theorem expandM2S14N31Pair6 (i : ℕ) :
    chunkM2S14N31Pair6 i = combine (subM2S14N31Pair6 i) 32 := by
  unfold chunkM2S14N31Pair6 fourthGroup subM2S14N31Pair6
  rw [show (2:ℕ)^(4+1) = 32 by decide]

def pieceM2S14N31Pair6_0 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair6_0_0) partM2S14N31Pair6_0_2) partM2S14N31Pair6_0_4) partM2S14N31Pair6_0_8) partM2S14N31Pair6_0_16) partM2S14N31Pair6_0_18) partM2S14N31Pair6_0_21)

theorem eqM2S14N31Pair6_0 : chunkM2S14N31Pair6 0 = pieceM2S14N31Pair6_0 := by
  have a0 := startPack (subM2S14N31Pair6 0)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair6_0_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair6_0_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair6_0_4
  have a16 := joinAt 8 8 16 rfl a8 spanM2S14N31Pair6_0_8
  have a18 := joinAt 16 2 18 rfl a16 spanM2S14N31Pair6_0_16
  have a21 := joinAt 18 3 21 rfl a18 spanM2S14N31Pair6_0_18
  have a32 := joinAt 21 11 32 rfl a21 spanM2S14N31Pair6_0_21
  exact (expandM2S14N31Pair6 0).trans a32

def pieceM2S14N31Pair6_1 : Packet := (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair6_1_0) partM2S14N31Pair6_1_2) partM2S14N31Pair6_1_5) partM2S14N31Pair6_1_9) partM2S14N31Pair6_1_18) partM2S14N31Pair6_1_21)

theorem eqM2S14N31Pair6_1 : chunkM2S14N31Pair6 1 = pieceM2S14N31Pair6_1 := by
  have a0 := startPack (subM2S14N31Pair6 1)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair6_1_0
  have a5 := joinAt 2 3 5 rfl a2 spanM2S14N31Pair6_1_2
  have a9 := joinAt 5 4 9 rfl a5 spanM2S14N31Pair6_1_5
  have a18 := joinAt 9 9 18 rfl a9 spanM2S14N31Pair6_1_9
  have a21 := joinAt 18 3 21 rfl a18 spanM2S14N31Pair6_1_18
  have a32 := joinAt 21 11 32 rfl a21 spanM2S14N31Pair6_1_21
  exact (expandM2S14N31Pair6 1).trans a32

def pieceM2S14N31Pair6_2 : Packet := (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair6_2_0) partM2S14N31Pair6_2_2) partM2S14N31Pair6_2_4) partM2S14N31Pair6_2_9) partM2S14N31Pair6_2_18) partM2S14N31Pair6_2_21)

theorem eqM2S14N31Pair6_2 : chunkM2S14N31Pair6 2 = pieceM2S14N31Pair6_2 := by
  have a0 := startPack (subM2S14N31Pair6 2)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair6_2_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair6_2_2
  have a9 := joinAt 4 5 9 rfl a4 spanM2S14N31Pair6_2_4
  have a18 := joinAt 9 9 18 rfl a9 spanM2S14N31Pair6_2_9
  have a21 := joinAt 18 3 21 rfl a18 spanM2S14N31Pair6_2_18
  have a32 := joinAt 21 11 32 rfl a21 spanM2S14N31Pair6_2_21
  exact (expandM2S14N31Pair6 2).trans a32

def pieceM2S14N31Pair6_3 : Packet := (plus blank partM2S14N31Pair6_3_0)

theorem eqM2S14N31Pair6_3 : chunkM2S14N31Pair6 3 = pieceM2S14N31Pair6_3 := by
  have a0 := startPack (subM2S14N31Pair6 3)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair6_3_0
  exact (expandM2S14N31Pair6 3).trans a32

def pieceM2S14N31Pair6_4 : Packet := (plus (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair6_4_0) partM2S14N31Pair6_4_2) partM2S14N31Pair6_4_4) partM2S14N31Pair6_4_8) partM2S14N31Pair6_4_17) partM2S14N31Pair6_4_20) partM2S14N31Pair6_4_25)

theorem eqM2S14N31Pair6_4 : chunkM2S14N31Pair6 4 = pieceM2S14N31Pair6_4 := by
  have a0 := startPack (subM2S14N31Pair6 4)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair6_4_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair6_4_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair6_4_4
  have a17 := joinAt 8 9 17 rfl a8 spanM2S14N31Pair6_4_8
  have a20 := joinAt 17 3 20 rfl a17 spanM2S14N31Pair6_4_17
  have a25 := joinAt 20 5 25 rfl a20 spanM2S14N31Pair6_4_20
  have a32 := joinAt 25 7 32 rfl a25 spanM2S14N31Pair6_4_25
  exact (expandM2S14N31Pair6 4).trans a32

def pieceM2S14N31Pair6_5 : Packet := (plus blank partM2S14N31Pair6_5_0)

theorem eqM2S14N31Pair6_5 : chunkM2S14N31Pair6 5 = pieceM2S14N31Pair6_5 := by
  have a0 := startPack (subM2S14N31Pair6 5)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair6_5_0
  exact (expandM2S14N31Pair6 5).trans a32

def pieceM2S14N31Pair6_6 : Packet := (plus blank partM2S14N31Pair6_6_0)

theorem eqM2S14N31Pair6_6 : chunkM2S14N31Pair6 6 = pieceM2S14N31Pair6_6 := by
  have a0 := startPack (subM2S14N31Pair6 6)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair6_6_0
  exact (expandM2S14N31Pair6 6).trans a32

def pieceM2S14N31Pair6_7 : Packet := (plus blank partM2S14N31Pair6_7_0)

theorem eqM2S14N31Pair6_7 : chunkM2S14N31Pair6 7 = pieceM2S14N31Pair6_7 := by
  have a0 := startPack (subM2S14N31Pair6 7)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair6_7_0
  exact (expandM2S14N31Pair6 7).trans a32

def pieceM2S14N31Pair6_8 : Packet := (plus (plus (plus (plus (plus (plus blank partM2S14N31Pair6_8_0) partM2S14N31Pair6_8_2) partM2S14N31Pair6_8_4) partM2S14N31Pair6_8_8) partM2S14N31Pair6_8_17) partM2S14N31Pair6_8_24)

theorem eqM2S14N31Pair6_8 : chunkM2S14N31Pair6 8 = pieceM2S14N31Pair6_8 := by
  have a0 := startPack (subM2S14N31Pair6 8)
  have a2 := joinAt 0 2 2 rfl a0 spanM2S14N31Pair6_8_0
  have a4 := joinAt 2 2 4 rfl a2 spanM2S14N31Pair6_8_2
  have a8 := joinAt 4 4 8 rfl a4 spanM2S14N31Pair6_8_4
  have a17 := joinAt 8 9 17 rfl a8 spanM2S14N31Pair6_8_8
  have a24 := joinAt 17 7 24 rfl a17 spanM2S14N31Pair6_8_17
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair6_8_24
  exact (expandM2S14N31Pair6 8).trans a32

def pieceM2S14N31Pair6_9 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair6_9_0) partM2S14N31Pair6_9_3) partM2S14N31Pair6_9_8) partM2S14N31Pair6_9_18) partM2S14N31Pair6_9_25)

theorem eqM2S14N31Pair6_9 : chunkM2S14N31Pair6 9 = pieceM2S14N31Pair6_9 := by
  have a0 := startPack (subM2S14N31Pair6 9)
  have a3 := joinAt 0 3 3 rfl a0 spanM2S14N31Pair6_9_0
  have a8 := joinAt 3 5 8 rfl a3 spanM2S14N31Pair6_9_3
  have a18 := joinAt 8 10 18 rfl a8 spanM2S14N31Pair6_9_8
  have a25 := joinAt 18 7 25 rfl a18 spanM2S14N31Pair6_9_18
  have a32 := joinAt 25 7 32 rfl a25 spanM2S14N31Pair6_9_25
  exact (expandM2S14N31Pair6 9).trans a32

def pieceM2S14N31Pair6_10 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair6_10_0) partM2S14N31Pair6_10_3) partM2S14N31Pair6_10_8) partM2S14N31Pair6_10_18) partM2S14N31Pair6_10_25)

theorem eqM2S14N31Pair6_10 : chunkM2S14N31Pair6 10 = pieceM2S14N31Pair6_10 := by
  have a0 := startPack (subM2S14N31Pair6 10)
  have a3 := joinAt 0 3 3 rfl a0 spanM2S14N31Pair6_10_0
  have a8 := joinAt 3 5 8 rfl a3 spanM2S14N31Pair6_10_3
  have a18 := joinAt 8 10 18 rfl a8 spanM2S14N31Pair6_10_8
  have a25 := joinAt 18 7 25 rfl a18 spanM2S14N31Pair6_10_18
  have a32 := joinAt 25 7 32 rfl a25 spanM2S14N31Pair6_10_25
  exact (expandM2S14N31Pair6 10).trans a32

def pieceM2S14N31Pair6_11 : Packet := (plus blank partM2S14N31Pair6_11_0)

theorem eqM2S14N31Pair6_11 : chunkM2S14N31Pair6 11 = pieceM2S14N31Pair6_11 := by
  have a0 := startPack (subM2S14N31Pair6 11)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair6_11_0
  exact (expandM2S14N31Pair6 11).trans a32

def pieceM2S14N31Pair6_12 : Packet := (plus (plus (plus (plus (plus blank partM2S14N31Pair6_12_0) partM2S14N31Pair6_12_3) partM2S14N31Pair6_12_8) partM2S14N31Pair6_12_18) partM2S14N31Pair6_12_24)

theorem eqM2S14N31Pair6_12 : chunkM2S14N31Pair6 12 = pieceM2S14N31Pair6_12 := by
  have a0 := startPack (subM2S14N31Pair6 12)
  have a3 := joinAt 0 3 3 rfl a0 spanM2S14N31Pair6_12_0
  have a8 := joinAt 3 5 8 rfl a3 spanM2S14N31Pair6_12_3
  have a18 := joinAt 8 10 18 rfl a8 spanM2S14N31Pair6_12_8
  have a24 := joinAt 18 6 24 rfl a18 spanM2S14N31Pair6_12_18
  have a32 := joinAt 24 8 32 rfl a24 spanM2S14N31Pair6_12_24
  exact (expandM2S14N31Pair6 12).trans a32

def pieceM2S14N31Pair6_13 : Packet := (plus blank partM2S14N31Pair6_13_0)

theorem eqM2S14N31Pair6_13 : chunkM2S14N31Pair6 13 = pieceM2S14N31Pair6_13 := by
  have a0 := startPack (subM2S14N31Pair6 13)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair6_13_0
  exact (expandM2S14N31Pair6 13).trans a32

def pieceM2S14N31Pair6_14 : Packet := (plus blank partM2S14N31Pair6_14_0)

theorem eqM2S14N31Pair6_14 : chunkM2S14N31Pair6 14 = pieceM2S14N31Pair6_14 := by
  have a0 := startPack (subM2S14N31Pair6 14)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair6_14_0
  exact (expandM2S14N31Pair6 14).trans a32

def pieceM2S14N31Pair6_15 : Packet := (plus blank partM2S14N31Pair6_15_0)

theorem eqM2S14N31Pair6_15 : chunkM2S14N31Pair6 15 = pieceM2S14N31Pair6_15 := by
  have a0 := startPack (subM2S14N31Pair6 15)
  have a32 := joinAt 0 32 32 rfl a0 spanM2S14N31Pair6_15_0
  exact (expandM2S14N31Pair6 15).trans a32

def allM2S14N31Pair6 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Pair6_0) pieceM2S14N31Pair6_1) pieceM2S14N31Pair6_2) pieceM2S14N31Pair6_3) pieceM2S14N31Pair6_4) pieceM2S14N31Pair6_5) pieceM2S14N31Pair6_6) pieceM2S14N31Pair6_7) pieceM2S14N31Pair6_8) pieceM2S14N31Pair6_9) pieceM2S14N31Pair6_10) pieceM2S14N31Pair6_11) pieceM2S14N31Pair6_12) pieceM2S14N31Pair6_13) pieceM2S14N31Pair6_14) pieceM2S14N31Pair6_15)

theorem paidM2S14N31Pair6 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Pair6 := by
  have eq : combine chunkM2S14N31Pair6 16 = allM2S14N31Pair6 := by
    have a0 := startPack chunkM2S14N31Pair6
    have a1 := growAt 0 1 rfl a0 eqM2S14N31Pair6_0
    have a2 := growAt 1 2 rfl a1 eqM2S14N31Pair6_1
    have a3 := growAt 2 3 rfl a2 eqM2S14N31Pair6_2
    have a4 := growAt 3 4 rfl a3 eqM2S14N31Pair6_3
    have a5 := growAt 4 5 rfl a4 eqM2S14N31Pair6_4
    have a6 := growAt 5 6 rfl a5 eqM2S14N31Pair6_5
    have a7 := growAt 6 7 rfl a6 eqM2S14N31Pair6_6
    have a8 := growAt 7 8 rfl a7 eqM2S14N31Pair6_7
    have a9 := growAt 8 9 rfl a8 eqM2S14N31Pair6_8
    have a10 := growAt 9 10 rfl a9 eqM2S14N31Pair6_9
    have a11 := growAt 10 11 rfl a10 eqM2S14N31Pair6_10
    have a12 := growAt 11 12 rfl a11 eqM2S14N31Pair6_11
    have a13 := growAt 12 13 rfl a12 eqM2S14N31Pair6_12
    have a14 := growAt 13 14 rfl a13 eqM2S14N31Pair6_13
    have a15 := growAt 14 15 rfl a14 eqM2S14N31Pair6_14
    have a16 := growAt 15 16 rfl a15 eqM2S14N31Pair6_15
    exact a16
  rw [←eq]
  exact pairs_ok h (by decide) (by decide) V2_4 V2_5 V2_6 V2_7 (i:=6) (by decide) rowM2S14N31Pair6

end BookExtension.Flags
