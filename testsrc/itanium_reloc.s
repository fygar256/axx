; itanium_reloc.s -- itanium.axx の試験（-o）。再配置の付くパターン行から 3 行に 1 行を選び、
; 外部の記号で組んだ束。.text とリロケーションが ia64-linux-gnu-as 2.43.1 と一致する。
; 最後の部分は局所ラベルへの分岐（その場で解決する）とデータの演算子。
	.extern ext
T:	nop.m 0 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! add r55 = ext+3728, r1 !! nop.i 0 !!!!
	nop.m 0 !! (p13) add r30 = @gprel(ext), r0 !! nop.i 0 !!!!
	nop.m 0 !! add r11 = @ltoffx(ext), r0 !! nop.i 0 !!!!
	nop.m 0 !! (p56) add r124 = @pltoff(ext), r2 !! nop.i 0 !!!!
	nop.m 0 !! add ret1 = @ltoff(@fptr(ext)), r0 !! nop.i 0 !!!!
	nop.m 0 !! (p34) add r91 = @tprel(ext), r1 !! nop.i 0 !!!!
	nop.m 0 !! add r115 = @ltoff(@dtpmod(ext+608)), r0 !! nop.i 0 !!!!
	nop.m 0 !! (p37) add r68 = @dtprel(ext), r2 !! nop.i 0 !!!!
	nop.m 0 !! add r110 = ext, r117 !! nop.i 0 !!!!
	nop.m 0 !! (p12) add r78 = @tprel(ext+3872), r93 !! nop.i 0 !!!!
	nop.m 0 !! addl r66 = ext, r0 !! nop.i 0 !!!!
	nop.m 0 !! (p48) addl ret3 = @gprel(ext), r1 !! nop.i 0 !!!!
	nop.m 0 !! addl r57 = @ltoffx(ext+3536), gp !! nop.i 0 !!!!
	nop.m 0 !! (p61) addl r48 = @pltoff(ext+1824), r0 !! nop.i 0 !!!!
	nop.m 0 !! addl ret0 = @ltoff(@fptr(ext)), r1 !! nop.i 0 !!!!
	nop.m 0 !! (p32) addl r30 = @tprel(ext+2496), r1 !! nop.i 0 !!!!
	nop.m 0 !! addl r11 = @ltoff(@dtpmod(ext)), r3 !! nop.i 0 !!!!
	nop.m 0 !! (p57) addl r106 = @dtprel(ext+1040), r2 !! nop.i 0 !!!!
	nop.m 0 !! addp4 r78 = ext+3792, r29 !! nop.i 0 !!!!
	nop.m 0 !! (p43) addp4 r78 = @tprel(ext+3472), r52 !! nop.i 0 !!!!
	nop.m 0 !! adds r53 = ext, r93 !! nop.i 0 !!!!
	nop.m 0 !! (p45) adds r94 = @tprel(ext+560), r116 !! nop.i 0 !!!!
	nop.m 0 !! nop.i 0 !! br ext+768 !!!!
	nop.m 0 !! nop.i 0 !! (p6) br.call.dpnt b6 = ext+3360 !!!!
	nop.m 0 !! nop.i 0 !! br.call.dpnt.few rp = ext !!!!
	nop.m 0 !! nop.i 0 !! (p27) br.call.dpnt.few.clr b5 = ext+3856 !!!!
	nop.m 0 !! nop.i 0 !! br.call.dpnt.many.clr b3 = ext+3776 !!!!
	nop.m 0 !! nop.i 0 !! (p32) br.call.dptk rp = ext+3008 !!!!
	nop.m 0 !! nop.i 0 !! br.call.dptk.few b6 = ext+1504 !!!!
	nop.m 0 !! nop.i 0 !! (p48) br.call.dptk.few.clr b1 = ext !!!!
	nop.m 0 !! nop.i 0 !! br.call.dptk.many.clr b4 = ext !!!!
	nop.m 0 !! nop.i 0 !! (p34) br.call.spnt b7 = ext+2848 !!!!
	nop.m 0 !! nop.i 0 !! br.call.spnt.few b2 = ext+1376 !!!!
	nop.m 0 !! nop.i 0 !! (p29) br.call.spnt.few.clr b4 = ext+3472 !!!!
	nop.m 0 !! nop.i 0 !! br.call.spnt.many.clr rp = ext+1760 !!!!
	nop.m 0 !! nop.i 0 !! (p53) br.call.sptk rp = ext+2432 !!!!
	nop.m 0 !! nop.i 0 !! br.call.sptk.few b1 = ext+2784 !!!!
	nop.m 0 !! nop.i 0 !! (p15) br.call.sptk.few.clr b0 = ext+3776 !!!!
	nop.m 0 !! nop.i 0 !! br.call.sptk.many.clr rp = ext+640 !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.dpnt.clr ext+2384 !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.dpnt.many ext+2816 !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.dptk.clr ext+1472 !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.dptk.many ext !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.spnt.clr ext+384 !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.spnt.many ext+1808 !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.sptk.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.sptk.many ext+1424 !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.dpnt.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.dpnt.many ext !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.dptk.clr ext+3792 !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.dptk.many ext+3744 !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.spnt.clr ext+1632 !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.spnt.many ext+1136 !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.sptk.clr ext+2736 !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.sptk.many ext+2832 !!!!
	nop.m 0 !! nop.i 0 !! (p50) br.clr ext+192 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.dpnt.clr ext+3008 !!!!
	nop.m 0 !! nop.i 0 !! (p21) br.cond.dpnt.few ext !!!!
	nop.m 0 !! nop.i 0 !! br.cond.dpnt.many ext !!!!
	nop.m 0 !! nop.i 0 !! (p35) br.cond.dpnt.many.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.cond.dptk.clr ext+2592 !!!!
	nop.m 0 !! nop.i 0 !! (p31) br.cond.dptk.few ext !!!!
	nop.m 0 !! nop.i 0 !! br.cond.dptk.many ext !!!!
	nop.m 0 !! nop.i 0 !! (p37) br.cond.dptk.many.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.cond.spnt.clr ext+944 !!!!
	nop.m 0 !! nop.i 0 !! (p24) br.cond.spnt.few ext !!!!
	nop.m 0 !! nop.i 0 !! br.cond.spnt.many ext+2064 !!!!
	nop.m 0 !! nop.i 0 !! (p25) br.cond.spnt.many.clr ext+384 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.sptk.clr ext !!!!
	nop.m 0 !! nop.i 0 !! (p26) br.cond.sptk.few ext+3824 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.sptk.many ext !!!!
	nop.m 0 !! nop.i 0 !! (p4) br.cond.sptk.many.clr ext+1088 !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.dpnt.few ext !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.dpnt.many.clr ext+448 !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.dptk.few ext+1616 !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.dptk.many.clr ext+32 !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.spnt.few ext+2080 !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.spnt.many.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.sptk.few ext+1936 !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.sptk.many.clr ext+208 !!!!
	nop.m 0 !! nop.i 0 !! br.dpnt.clr ext+4016 !!!!
	nop.m 0 !! nop.i 0 !! (p16) br.dpnt.few ext+3232 !!!!
	nop.m 0 !! nop.i 0 !! br.dpnt.many ext+1680 !!!!
	nop.m 0 !! nop.i 0 !! (p46) br.dpnt.many.clr ext+4080 !!!!
	nop.m 0 !! nop.i 0 !! br.dptk.clr ext !!!!
	nop.m 0 !! nop.i 0 !! (p28) br.dptk.few ext+1408 !!!!
	nop.m 0 !! nop.i 0 !! br.dptk.many ext !!!!
	nop.m 0 !! nop.i 0 !! (p29) br.dptk.many.clr ext+2736 !!!!
	nop.m 0 !! nop.i 0 !! br.few.clr ext !!!!
	nop.m 0 !! nop.i 0 !! (p38) br.many ext !!!!
	nop.m 0 !! nop.i 0 !! br.spnt ext+416 !!!!
	nop.m 0 !! nop.i 0 !! (p53) br.spnt.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.spnt.few.clr ext+1328 !!!!
	nop.m 0 !! nop.i 0 !! (p30) br.spnt.many ext+1920 !!!!
	nop.m 0 !! nop.i 0 !! br.sptk ext+2608 !!!!
	nop.m 0 !! nop.i 0 !! (p0) br.sptk.clr ext+1632 !!!!
	nop.m 0 !! nop.i 0 !! br.sptk.few.clr ext !!!!
	nop.m 0 !! nop.i 0 !! (p46) br.sptk.many ext+4080 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.dpnt ext !!!!
	nop.m 0 !! nop.i 0 !! (p56) br.wexit.dpnt.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.dpnt.few.clr ext+2560 !!!!
	nop.m 0 !! nop.i 0 !! (p49) br.wexit.dpnt.many ext+992 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.dptk ext+3968 !!!!
	nop.m 0 !! nop.i 0 !! (p54) br.wexit.dptk.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.dptk.few.clr ext+3584 !!!!
	nop.m 0 !! nop.i 0 !! (p31) br.wexit.dptk.many ext+3888 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.spnt ext !!!!
	nop.m 0 !! nop.i 0 !! (p34) br.wexit.spnt.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.spnt.few.clr ext+496 !!!!
	nop.m 0 !! nop.i 0 !! (p34) br.wexit.spnt.many ext+2816 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.sptk ext !!!!
	nop.m 0 !! nop.i 0 !! (p25) br.wexit.sptk.clr ext+3552 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.sptk.few.clr ext !!!!
	nop.m 0 !! nop.i 0 !! (p19) br.wexit.sptk.many ext !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.dpnt ext !!!!
	nop.m 0 !! nop.i 0 !! (p43) br.wtop.dpnt.clr ext+2368 !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.dpnt.few.clr ext+2768 !!!!
	nop.m 0 !! nop.i 0 !! (p27) br.wtop.dpnt.many ext !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.dptk ext !!!!
	nop.m 0 !! nop.i 0 !! (p49) br.wtop.dptk.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.dptk.few.clr ext+592 !!!!
	nop.m 0 !! nop.i 0 !! (p55) br.wtop.dptk.many ext+784 !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.spnt ext !!!!
	nop.m 0 !! nop.i 0 !! (p31) br.wtop.spnt.clr ext !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.spnt.few.clr ext+2656 !!!!
	nop.m 0 !! nop.i 0 !! (p14) br.wtop.spnt.many ext+3424 !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.sptk ext+1872 !!!!
	nop.m 0 !! nop.i 0 !! (p24) br.wtop.sptk.clr ext+2096 !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.sptk.few.clr ext !!!!
	nop.m 0 !! nop.i 0 !! (p48) br.wtop.sptk.many ext+208 !!!!
	nop.m 0 !! brl ext !!!!
	nop.m 0 !! (p29) brl.call.dpnt b7 = ext !!!!
	nop.m 0 !! brl.call.dpnt.few rp = ext+3968 !!!!
	nop.m 0 !! (p56) brl.call.dpnt.few.clr b0 = ext+672 !!!!
	nop.m 0 !! brl.call.dpnt.many.clr b5 = ext !!!!
	nop.m 0 !! (p32) brl.call.dptk b2 = ext !!!!
	nop.m 0 !! brl.call.dptk.few b6 = ext+1856 !!!!
	nop.m 0 !! (p58) brl.call.dptk.few.clr b1 = ext !!!!
	nop.m 0 !! brl.call.dptk.many.clr rp = ext+1664 !!!!
	nop.m 0 !! (p19) brl.call.spnt b4 = ext !!!!
	nop.m 0 !! brl.call.spnt.few b5 = ext !!!!
	nop.m 0 !! (p49) brl.call.spnt.few.clr rp = ext !!!!
	nop.m 0 !! brl.call.spnt.many.clr b0 = ext+400 !!!!
	nop.m 0 !! (p52) brl.call.sptk b6 = ext+2560 !!!!
	nop.m 0 !! brl.call.sptk.few b3 = ext+1856 !!!!
	nop.m 0 !! (p51) brl.call.sptk.few.clr b7 = ext !!!!
	nop.m 0 !! brl.call.sptk.many.clr b1 = ext !!!!
	nop.m 0 !! (p0) brl.clr ext !!!!
	nop.m 0 !! brl.cond.dpnt.clr ext+1664 !!!!
	nop.m 0 !! (p36) brl.cond.dpnt.few ext !!!!
	nop.m 0 !! brl.cond.dpnt.many ext !!!!
	nop.m 0 !! (p7) brl.cond.dpnt.many.clr ext+544 !!!!
	nop.m 0 !! brl.cond.dptk.clr ext !!!!
	nop.m 0 !! (p2) brl.cond.dptk.few ext+2400 !!!!
	nop.m 0 !! brl.cond.dptk.many ext+2560 !!!!
	nop.m 0 !! (p15) brl.cond.dptk.many.clr ext+1200 !!!!
	nop.m 0 !! brl.cond.spnt.clr ext+896 !!!!
	nop.m 0 !! (p47) brl.cond.spnt.few ext+3648 !!!!
	nop.m 0 !! brl.cond.spnt.many ext+1648 !!!!
	nop.m 0 !! (p7) brl.cond.spnt.many.clr ext !!!!
	nop.m 0 !! brl.cond.sptk.clr ext+2080 !!!!
	nop.m 0 !! (p63) brl.cond.sptk.few ext !!!!
	nop.m 0 !! brl.cond.sptk.many ext+3280 !!!!
	nop.m 0 !! (p50) brl.cond.sptk.many.clr ext !!!!
	nop.m 0 !! brl.dpnt.clr ext+1936 !!!!
	nop.m 0 !! (p15) brl.dpnt.few ext+2128 !!!!
	nop.m 0 !! brl.dpnt.many ext !!!!
	nop.m 0 !! (p9) brl.dpnt.many.clr ext !!!!
	nop.m 0 !! brl.dptk.clr ext+1744 !!!!
	nop.m 0 !! (p35) brl.dptk.few ext !!!!
	nop.m 0 !! brl.dptk.many ext+3840 !!!!
	nop.m 0 !! (p53) brl.dptk.many.clr ext+624 !!!!
	nop.m 0 !! brl.few.clr ext+576 !!!!
	nop.m 0 !! (p34) brl.many ext !!!!
	nop.m 0 !! brl.spnt ext+1744 !!!!
	nop.m 0 !! (p56) brl.spnt.clr ext !!!!
	nop.m 0 !! brl.spnt.few.clr ext+3056 !!!!
	nop.m 0 !! (p35) brl.spnt.many ext+3024 !!!!
	nop.m 0 !! brl.sptk ext !!!!
	nop.m 0 !! (p37) brl.sptk.clr ext+1904 !!!!
	nop.m 0 !! brl.sptk.few.clr ext !!!!
	nop.m 0 !! (p30) brl.sptk.many ext !!!!
	nop.m 0 !! nop.i 0 !! brp.dptk ext+1904, T+3632 !!!!
	nop.m 0 !! nop.i 0 !! brp.exit.imp ext+784, T+3600 !!!!
	nop.m 0 !! nop.i 0 !! brp.sptk ext, T+6784 !!!!
	(p16) chk.a.clr ret0, ext+688 !! nop.i 0 !! nop.i 0 !!!!
	chk.a.nc r71, ext+3072 !! nop.i 0 !! nop.i 0 !!!!
	(p7) chk.a.nc f83, ext+3424 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! chk.s r122, ext+1168 !! nop.i 0 !!!!
	nop.m 0 !! (p48) chk.s.i r100, ext+320 !! nop.i 0 !!!!
	nop.m 0 !! fchkf ext+3536 !! nop.i 0 !!!!
	nop.m 0 !! (p51) fchkf.s0 ext+3632 !! nop.i 0 !!!!
	nop.m 0 !! fchkf.s2 ext !! nop.i 0 !!!!
	nop.m 0 !! (p28) fchkf.s3 ext !! nop.i 0 !!!!
	nop.m 0 !! mov r97 = ext !! nop.i 0 !!!!
	nop.m 0 !! (p18) mov r94 = @gprel(ext+400) !! nop.i 0 !!!!
	nop.m 0 !! mov r64 = @ltoffx(ext) !! nop.i 0 !!!!
	nop.m 0 !! (p3) mov r119 = @pltoff(ext+1856) !! nop.i 0 !!!!
	nop.m 0 !! mov r111 = @ltoff(@fptr(ext)) !! nop.i 0 !!!!
	nop.m 0 !! (p33) mov r74 = @tprel(ext+4032) !! nop.i 0 !!!!
	nop.m 0 !! mov r42 = @ltoff(@dtpmod(ext+2816)) !! nop.i 0 !!!!
	nop.m 0 !! (p59) mov r101 = @dtprel(ext+992) !! nop.i 0 !!!!
	nop.m 0 !! movl ret1 = ext !!!!
	nop.m 0 !! (p19) movl r98 = @gprel(ext+1056) !!!!
	nop.m 0 !! movl r59 = @pltoff(ext+208) !!!!
	nop.m 0 !! (p41) movl sp = @fptr(ext) !!!!
	nop.m 0 !! movl r10 = @ltoff(@fptr(ext)) !!!!
	nop.m 0 !! (p46) movl r113 = @tprel(ext+992) !!!!
L1:	chk.s.m r1, L2 !! chk.s.i r2, L2 !! nop.i 0 !!!!
	nop.m 0 !! fchkf L2 !! nop.i 0 !!!!
	nop.m 0 !! nop.i 0 !! brp.sptk L2, L3 !!!!
L2:	nop.m 0 !! brl.sptk.few L1 !!!!
L3:	nop.m 0 !! nop.i 0 !! br.cond.sptk L1 !!!!
	nop.m 0 !! movl r1 = ext+0x1234 !!!!
	addl r2 = @gprel(ext), gp !! mov r3 = @ltoff(@fptr(ext)) !! adds r4 = @tprel(ext), r13 !!!!
	ld8.mov r3 = [r2], ext !! addl r5 = @ltoffx(ext), gp !! nop.i 0 !!!!
	.section .data
D:	data8 ext+8
	data4 ext
	data8 @fptr(ext)
	data8 @pcrel(ext)
	data4 @gprel(ext+4)
	data8.ua @ltoff(@fptr(ext))
	data4 @secrel(ext)
	data8 @segrel(ext)
	data8 @dtpmod(ext)
	data8 @tprel(ext)
	data2 0x1234
	data1 7
