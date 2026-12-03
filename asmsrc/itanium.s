; itanium.s -- itanium.axx の試験（-b）。命令表の全パターン行から 12 行に 1 行を選んで乱数の
; オペランドで組んだ束と、束の組み方の試験。ファイル全体が ia64-linux-gnu-as 2.43.1 と一致する。
T:	nop.m 0 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! add r2 = r52, r25 !! nop.i 0 !!!!
	nop.m 0 !! add r52 = 716303, r0 !! nop.i 0 !!!!
	nop.m 0 !! add r19 = 1023656, r1 !! nop.i 0 !!!!
	nop.m 0 !! addl r96 = 1823150, gp !! nop.i 0 !!!!
	nop.m 0 !! addl r102 = 2097151, r2 !! nop.i 0 !!!!
	nop.m 0 !! addp4 r127 = -8192, gp !! nop.i 0 !!!!
	alloc r56 = ar.pfs, 16, 12, 24, 8 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! nop.i 0 !! br T-30672 !!!!
	nop.m 0 !! nop.i 0 !! br.call.dpnt.few rp = T-47504 !!!!
	nop.m 0 !! nop.i 0 !! br.call.dpnt.many.clr b0 = T-1920 !!!!
	nop.m 0 !! nop.i 0 !! br.call.dptk.few b3 = T+8032 !!!!
	nop.m 0 !! nop.i 0 !! br.call.dptk.many.clr b7 = T-65072 !!!!
	nop.m 0 !! nop.i 0 !! br.call.spnt.few b3 = T-18000 !!!!
	nop.m 0 !! nop.i 0 !! br.call.spnt.many.clr b5 = T-2448 !!!!
	nop.m 0 !! nop.i 0 !! br.call.sptk.few b1 = T-39552 !!!!
	nop.m 0 !! nop.i 0 !! br.call.sptk.many.clr rp = T-29440 !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.dptk.many T-51536 !!!!
	nop.m 0 !! nop.i 0 !! br.cexit.sptk.many T+59392 !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.dptk.many T+15776 !!!!
	nop.m 0 !! nop.i 0 !! br.cloop.sptk.many T-3248 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.dpnt.clr T-58928 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.dpnt.many T+7344 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.dptk.clr T-5504 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.dptk.many T-10512 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.spnt.clr T+42896 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.spnt.many T+5888 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.sptk.clr T-1488 !!!!
	nop.m 0 !! nop.i 0 !! br.cond.sptk.many T+41776 !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.dptk T+8160 !!!!
	nop.m 0 !! nop.i 0 !! br.ctop.sptk T-768 !!!!
	nop.m 0 !! nop.i 0 !! br.dpnt.clr T-21168 !!!!
	nop.m 0 !! nop.i 0 !! br.dpnt.many T-16336 !!!!
	nop.m 0 !! nop.i 0 !! br.dptk.clr T-52432 !!!!
	nop.m 0 !! nop.i 0 !! br.dptk.many T+44240 !!!!
	nop.m 0 !! nop.i 0 !! br.few.clr T-35536 !!!!
	nop.m 0 !! nop.i 0 !! br.ia.dpnt.many.clr b6 !!!!
	nop.m 0 !! nop.i 0 !! br.ia.dptk.many.clr b4 !!!!
	nop.m 0 !! nop.i 0 !! br.ia.spnt.many.clr rp !!!!
	nop.m 0 !! nop.i 0 !! br.ia.sptk.many.clr rp !!!!
	nop.m 0 !! nop.i 0 !! br.ret.dpnt.clr b1 !!!!
	nop.m 0 !! nop.i 0 !! br.ret.dptk.clr b6 !!!!
	nop.m 0 !! nop.i 0 !! br.ret.spnt.clr b5 !!!!
	nop.m 0 !! nop.i 0 !! br.ret.sptk.clr b4 !!!!
	nop.m 0 !! nop.i 0 !! br.spnt T+50672 !!!!
	nop.m 0 !! nop.i 0 !! br.spnt.few.clr T+46112 !!!!
	nop.m 0 !! nop.i 0 !! br.sptk T+26976 !!!!
	nop.m 0 !! nop.i 0 !! br.sptk.few.clr T-44800 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.dpnt.clr T+65136 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.dptk.clr T+20752 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.spnt.clr T+45568 !!!!
	nop.m 0 !! nop.i 0 !! br.wexit.sptk.clr T-62128 !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.dpnt.clr T+18000 !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.dptk.clr T-48144 !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.spnt.clr T-25920 !!!!
	nop.m 0 !! nop.i 0 !! br.wtop.sptk.clr T+16800 !!!!
	nop.m 0 !! nop.i 0 !! break.b 933523 !!!!
	nop.m 0 !! brl.call.dpnt b2 = T-59024 !!!!
	nop.m 0 !! brl.call.dptk b3 = T+27856 !!!!
	nop.m 0 !! brl.call.spnt b3 = T+43488 !!!!
	nop.m 0 !! brl.call.sptk b5 = T+37648 !!!!
	nop.m 0 !! brl.clr T+57536 !!!!
	nop.m 0 !! brl.cond.dpnt.many.clr T-14352 !!!!
	nop.m 0 !! brl.cond.dptk.many.clr T-22720 !!!!
	nop.m 0 !! brl.cond.spnt.many.clr T-34192 !!!!
	nop.m 0 !! brl.cond.sptk.many.clr T-53824 !!!!
	nop.m 0 !! brl.dpnt.many.clr T-4272 !!!!
	nop.m 0 !! brl.dptk.many.clr T+47264 !!!!
	nop.m 0 !! brl.spnt.clr T+19072 !!!!
	nop.m 0 !! brl.sptk.clr T+65536 !!!!
	nop.m 0 !! nop.i 0 !! brp.dptk.imp rp, T-1488 !!!!
	nop.m 0 !! nop.i 0 !! brp.sptk.imp rp, T-944 !!!!
	chk.s f57, T+35792 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.eq p57, p61 = r120, r4 !! nop.i 0 !!!!
	nop.m 0 !! cmp.eq.and p9, p33 = -101, tp !! nop.i 0 !!!!
	nop.m 0 !! cmp.eq.andcm p28 = r91, sp !! nop.i 0 !!!!
	nop.m 0 !! cmp.eq.or p34, p3 = 66, r120 !! nop.i 0 !!!!
	nop.m 0 !! cmp.eq.orcm p32 = ret0, r11 !! nop.i 0 !!!!
	nop.m 0 !! cmp.eq.unc p35, p8 = -128, r78 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ge.and p8, p0 = r0, r38 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ge.and.orcm p45, p35 = r119, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ge.or p50, p52 = r0, r90 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ge.or.andcm p5, p40 = ret3, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ge.unc p10, p51 = r14, r89 !! nop.i 0 !!!!
	nop.m 0 !! cmp.geu p60, p3 = 62, r10 !! nop.i 0 !!!!
	nop.m 0 !! cmp.gt p25, p30 = r53, r55 !! nop.i 0 !!!!
	nop.m 0 !! cmp.gt.and p16, p17 = r89, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.gt.andcm p10 = r0, gp !! nop.i 0 !!!!
	nop.m 0 !! cmp.gt.or p32, p46 = r14, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.gt.orcm p59 = r0, r28 !! nop.i 0 !!!!
	nop.m 0 !! cmp.gt.unc p15, p9 = -127, r115 !! nop.i 0 !!!!
	nop.m 0 !! cmp.gtu.unc p7, p36 = r66, r98 !! nop.i 0 !!!!
	nop.m 0 !! cmp.le p38, p40 = -113, tp !! nop.i 0 !!!!
	nop.m 0 !! cmp.le.and.orcm p27, p42 = r0, r9 !! nop.i 0 !!!!
	nop.m 0 !! cmp.le.andcm p10 = r41, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.le.or.andcm p10, p29 = r0, r125 !! nop.i 0 !!!!
	nop.m 0 !! cmp.le.orcm p16 = r45, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.leu p9, p24 = r22, r31 !! nop.i 0 !!!!
	nop.m 0 !! cmp.leu.unc p61, p57 = 73, r14 !! nop.i 0 !!!!
	nop.m 0 !! cmp.lt.and p37, p5 = r0, r114 !! nop.i 0 !!!!
	nop.m 0 !! cmp.lt.and.orcm p22, p52 = ret0, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.lt.or p19, p52 = r0, sp !! nop.i 0 !!!!
	nop.m 0 !! cmp.lt.or.andcm p16, p40 = r22, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp.lt.unc p39, p46 = r23, r106 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ltu p55, p36 = -85, r62 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ne p41, p5 = r86, r99 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ne.and p25, p22 = 119, r24 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ne.andcm p1 = r37, r29 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ne.or p35, p50 = 18, r102 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ne.orcm p46 = r35, r27 !! nop.i 0 !!!!
	nop.m 0 !! cmp.ne.unc p14, p14 = 93, r117 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.eq.and p48, p60 = r82, r25 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.eq.and.orcm p14, p15 = r26, r41 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.eq.or p38, p44 = r111, r28 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.eq.or.andcm p48, p13 = -128, gp !! nop.i 0 !!!!
	nop.m 0 !! cmp4.eq.unc p22, p38 = ret3, r56 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ge p34, p62 = -83, r35 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ge.and.orcm p19, p36 = r0, r46 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ge.andcm p54 = r111, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ge.or.andcm p44, p57 = r0, r62 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ge.orcm p0 = r120, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.geu p34, p0 = r112, r26 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.geu.unc p18, p15 = -99, r99 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.gt.and p41, p14 = r0, ret3 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.gt.and.orcm p53, p37 = r44, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.gt.or p9, p1 = r0, r39 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.gt.or.andcm p35, p2 = r13, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.gt.unc p63, p14 = r88, r119 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.gtu p57, p41 = 6, r37 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.le p22, p52 = r113, r71 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.le.and p28, p44 = ret1, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.le.andcm p26 = r0, r20 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.le.or p18, p20 = r91, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.le.orcm p17 = r0, r54 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.le.unc p3, p33 = 57, r104 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.leu.unc p0, p44 = r64, r34 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.lt p35, p32 = 28, tp !! nop.i 0 !!!!
	nop.m 0 !! cmp4.lt.and.orcm p57, p38 = r0, r86 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.lt.andcm p21 = r73, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.lt.or.andcm p22, p56 = r0, r12 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.lt.orcm p43 = r40, r0 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ltu p35, p13 = r105, r49 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ltu.unc p22, p44 = 4294967249, r112 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ne.and p1, p20 = r88, r63 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ne.and.orcm p48, p63 = r40, r81 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ne.or p21, p25 = ret1, r11 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ne.or.andcm p16, p34 = -128, r26 !! nop.i 0 !!!!
	nop.m 0 !! cmp4.ne.unc p26, p0 = r6, r62 !! nop.i 0 !!!!
	cmp8xchg16.acq.nt1 ret3 = [r11], r29, ar.csd, ar32 !! nop.i 0 !! nop.i 0 !!!!
	cmp8xchg16.rel.nt1 ret3 = [r117], r15, ar25, ar.ccv !! nop.i 0 !! nop.i 0 !!!!
	cmpxchg1.acq.nt1 r118 = [r47], r99, ar32 !! nop.i 0 !! nop.i 0 !!!!
	cmpxchg1.rel.nt1 tp = [r7], r30, ar32 !! nop.i 0 !! nop.i 0 !!!!
	cmpxchg2.acq.nt1 r112 = [r23], r116, ar.ccv !! nop.i 0 !! nop.i 0 !!!!
	cmpxchg2.rel.nt1 r31 = [r23], ret2, ar.ccv !! nop.i 0 !! nop.i 0 !!!!
	cmpxchg4.acq.nt1 r94 = [r6], ret2, ar.ccv !! nop.i 0 !! nop.i 0 !!!!
	cmpxchg4.rel.nt1 r26 = [r85], r101, ar.ccv !! nop.i 0 !! nop.i 0 !!!!
	cmpxchg8.acq.nt1 r37 = [r83], r38, ar.ccv !! nop.i 0 !! nop.i 0 !!!!
	cmpxchg8.rel.nt1 r75 = [r39], r118, ar.ccv !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! (p27) czx1.r r1 = r97 !! nop.i 0 !!!!
	nop.m 0 !! (p45) dep.z r50 = -93, 46, 64 !! nop.i 0 !!!!
	nop.m 0 !! fadd.d.s0 f88 = f97, f98 !! nop.i 0 !!!!
	nop.m 0 !! fadd.s.s1 farg4 = farg6, f47 !! nop.i 0 !!!!
	nop.m 0 !! fadd.s3 f91 = f119, farg7 !! nop.i 0 !!!!
	nop.m 0 !! famin fret3 = f34, f81 !! nop.i 0 !!!!
	nop.m 0 !! fandcm fret6 = f20, f25 !! nop.i 0 !!!!
	nop.m 0 !! fchkf.s2 T-59072 !! nop.i 0 !!!!
	nop.m 0 !! fclass.m p33, p22 = f61, @pos !! nop.i 0 !!!!
	nop.m 0 !! fclass.m p8, p52 = f120, @natval !! nop.i 0 !!!!
	nop.m 0 !! fclass.m p48 = f78, @neg !! nop.i 0 !!!!
	nop.m 0 !! fclass.m.unc p43, p59 = f16, 350 !! nop.i 0 !!!!
	nop.m 0 !! fclass.m.unc p50, p63 = f39, @zero !! nop.i 0 !!!!
	nop.m 0 !! fclass.m.unc p61 = f101, @nat !! nop.i 0 !!!!
	nop.m 0 !! fclass.m.unc p63 = f85, @unorm !! nop.i 0 !!!!
	nop.m 0 !! fclass.nm p39, p44 = f95, @qnan !! nop.i 0 !!!!
	nop.m 0 !! fclass.nm p28, p44 = f8, @norm !! nop.i 0 !!!!
	nop.m 0 !! fclass.nm p13 = f9, @snan !! nop.i 0 !!!!
	nop.m 0 !! fclass.nm p61 = f53, @inf !! nop.i 0 !!!!
	nop.m 0 !! fclass.nm.unc p42, p15 = farg4, @pos !! nop.i 0 !!!!
	nop.m 0 !! fclass.nm.unc p5, p33 = f59, @natval !! nop.i 0 !!!!
	nop.m 0 !! fclass.nm.unc p0 = f97, @neg !! nop.i 0 !!!!
	nop.m 0 !! fclrf !! nop.i 0 !!!!
	nop.m 0 !! fcmp.eq p36, p38 = f66, f2 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.eq.s2 p20 = f0, farg6 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.eq.unc.s0 p49 = fret0, farg4 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.eq.unc.s3 p22 = f94, f51 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ge.s1 p20 = f39, f40 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ge.unc p16, p37 = fret6, f126 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ge.unc.s2 p63 = farg7, f13 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.gt.s0 p21 = f89, f122 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.gt.s3 p21 = f113, f46 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.gt.unc.s1 p15 = farg6, f111 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.le p49, p33 = f124, f64 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.le.s2 p23 = f54, f120 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.le.unc.s0 p26 = fret1, f120 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.le.unc.s3 p23 = fret3, f64 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.lt.s1 p19 = f85, f58 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.lt.unc p18, p61 = f55, f13 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.lt.unc.s2 p12 = f7, f62 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.neq.s0 p15 = f70, fret2 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.neq.s3 p46 = fret2, f66 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.neq.unc.s1 p0 = f55, f74 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nge p38, p28 = f61, farg4 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nge.s2 p29 = f1, f2 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nge.unc.s0 p52 = f33, f101 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nge.unc.s3 p6 = f94, f123 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ngt.s1 p25 = fret6, f110 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ngt.unc p5, p50 = f118, farg6 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ngt.unc.s2 p21 = f3, f125 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nle.s0 p63 = f14, f83 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nle.s3 p58 = f75, f115 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nle.unc.s1 p45 = f39, farg1 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nlt p57, p3 = fret1, f115 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nlt.s2 p14 = f26, f118 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nlt.unc.s0 p14 = f113, f98 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.nlt.unc.s3 p47 = f19, f52 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ord.s1 p7 = f114, f43 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ord.unc p31, p47 = f5, fret3 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.ord.unc.s2 p18 = f39, f9 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.unord.s0 p2 = f3, f71 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.unord.s3 p54 = f14, f122 !! nop.i 0 !!!!
	nop.m 0 !! fcmp.unord.unc.s1 p28 = f59, farg4 !! nop.i 0 !!!!
	nop.m 0 !! fcvt.fx.s0 f35 = fret7 !! nop.i 0 !!!!
	nop.m 0 !! fcvt.fx.trunc.s1 f44 = f40 !! nop.i 0 !!!!
	nop.m 0 !! fcvt.fxu.s2 f0 = f74 !! nop.i 0 !!!!
	nop.m 0 !! fcvt.fxu.trunc.s3 fret0 = f68 !! nop.i 0 !!!!
	nop.m 0 !! fcvt.xuf.d.s2 f12 = f74 !! nop.i 0 !!!!
	nop.m 0 !! fcvt.xuf.s.s3 f54 = f93 !! nop.i 0 !!!!
	fetchadd4.acq.nt1 r99 = [tp], 1 !! nop.i 0 !! nop.i 0 !!!!
	fetchadd8.acq.nt1 ret2 = [r7], -8 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! (p5) fma farg2 = f98, f39, f4 !! nop.i 0 !!!!
	nop.m 0 !! (p16) fma.s f17 = f12, f88, farg3 !! nop.i 0 !!!!
	nop.m 0 !! (p45) fma.s1 fret5 = f92, f9, f117 !! nop.i 0 !!!!
	nop.m 0 !! (p45) fmax.s2 f38 = f29, f76 !! nop.i 0 !!!!
	nop.m 0 !! (p43) fmin.s0 fret0 = f40, f74 !! nop.i 0 !!!!
	nop.m 0 !! (p50) fmix.r farg6 = f79, f60 !! nop.i 0 !!!!
	nop.m 0 !! (p63) fmpy.d.s3 f100 = f112, f91 !! nop.i 0 !!!!
	nop.m 0 !! (p45) fmpy.s0 f45 = farg2, f38 !! nop.i 0 !!!!
	nop.m 0 !! (p25) fms.d.s0 f29 = f18, f80, f36 !! nop.i 0 !!!!
	nop.m 0 !! (p4) fms.s.s1 f34 = f11, farg0, f99 !! nop.i 0 !!!!
	nop.m 0 !! (p31) fms.s3 f117 = f8, f86, farg5 !! nop.i 0 !!!!
	nop.m 0 !! (p38) fnma.d.s1 f85 = farg4, f52, f70 !! nop.i 0 !!!!
	nop.m 0 !! (p53) fnma.s.s2 f33 = farg3, f106, fret5 !! nop.i 0 !!!!
	nop.m 0 !! (p15) fnmpy fret0 = f88, f12 !! nop.i 0 !!!!
	nop.m 0 !! (p26) fnmpy.s f121 = fret6, f121 !! nop.i 0 !!!!
	nop.m 0 !! (p42) fnmpy.s1 f71 = f73, farg0 !! nop.i 0 !!!!
	nop.m 0 !! (p59) fnorm.d.s1 f10 = farg7 !! nop.i 0 !!!!
	nop.m 0 !! (p34) fnorm.s.s2 f88 = f12 !! nop.i 0 !!!!
	nop.m 0 !! (p48) for fret4 = f30, f88 !! nop.i 0 !!!!
	nop.m 0 !! (p56) fpamax.s2 f68 = f31, f39 !! nop.i 0 !!!!
	nop.m 0 !! (p25) fpamin.s3 f96 = farg1, f78 !! nop.i 0 !!!!
	nop.m 0 !! (p58) fpcmp.ge f74 = f57, f46 !! nop.i 0 !!!!
	nop.m 0 !! (p27) fpcmp.gt.s0 fret5 = fret3, fret2 !! nop.i 0 !!!!
	nop.m 0 !! (p21) fpcmp.le.s1 fret4 = f6, f74 !! nop.i 0 !!!!
	nop.m 0 !! (p31) fpcmp.lt.s2 f28 = f50, f42 !! nop.i 0 !!!!
	nop.m 0 !! (p43) fpcmp.neq.s3 f9 = f100, fret5 !! nop.i 0 !!!!
	nop.m 0 !! (p25) fpcmp.ngt f99 = f119, f120 !! nop.i 0 !!!!
	nop.m 0 !! (p42) fpcmp.nle.s0 farg0 = f74, f92 !! nop.i 0 !!!!
	nop.m 0 !! (p36) fpcmp.nlt.s1 f1 = f126, f18 !! nop.i 0 !!!!
	nop.m 0 !! (p33) fpcmp.ord.s2 f48 = fret7, farg7 !! nop.i 0 !!!!
	nop.m 0 !! (p21) fpcmp.unord.s3 fret4 = f100, farg6 !! nop.i 0 !!!!
	nop.m 0 !! (p57) fpcvt.fx.trunc farg4 = f97 !! nop.i 0 !!!!
	nop.m 0 !! (p4) fpcvt.fxu.s0 fret0 = f1 !! nop.i 0 !!!!
	nop.m 0 !! (p9) fpcvt.fxu.trunc.s1 farg3 = f74 !! nop.i 0 !!!!
	nop.m 0 !! (p29) fpma.s2 f46 = fret2, f29, farg7 !! nop.i 0 !!!!
	nop.m 0 !! (p11) fpmax.s3 farg0 = farg2, f111 !! nop.i 0 !!!!
	nop.m 0 !! (p17) fpmin.s1 f48 = f47, f93 !! nop.i 0 !!!!
	nop.m 0 !! (p18) fpmpy.s2 f40 = f101, f123 !! nop.i 0 !!!!
	nop.m 0 !! (p6) fpms.s3 f75 = fret3, farg3, f61 !! nop.i 0 !!!!
	nop.m 0 !! (p62) fpnma.s2 f25 = f65, fret6, farg6 !! nop.i 0 !!!!
	nop.m 0 !! (p54) fpnmpy.s3 f71 = farg3, f45 !! nop.i 0 !!!!
	nop.m 0 !! (p23) fprsqrta f103, p7 = f94 !! nop.i 0 !!!!
	nop.m 0 !! (p50) frcpa.s0 fret7, p32 = f56, f88 !! nop.i 0 !!!!
	nop.m 0 !! (p21) frsqrta.s1 f28, p12 = f21 !! nop.i 0 !!!!
	nop.m 0 !! (p58) fsetc.s1 0, 0 !! nop.i 0 !!!!
	nop.m 0 !! (p0) fsub.d.s1 f75 = fret0, farg5 !! nop.i 0 !!!!
	nop.m 0 !! (p45) fsub.s.s2 farg7 = f4, fret2 !! nop.i 0 !!!!
	nop.m 0 !! (p3) fswap f91 = f29, f69 !! nop.i 0 !!!!
	nop.m 0 !! (p25) fxor f15 = farg2, f21 !! nop.i 0 !!!!
	nop.m 0 !! (p61) hint @pause !! nop.i 0 !!!!
	nop.m 0 !! (p15) hint.f @pause !! nop.i 0 !!!!
	(p59) hint.m @pause !! nop.i 0 !! nop.i 0 !!!!
	(p6) itc.d r24 !!!! nop.m 0 !! nop.i 0 !!!!
	(p44) ld1 r122 = [ret1], -142 !! nop.i 0 !! nop.i 0 !!!!
	(p31) ld1.a.d3 ret2 = [sp] !! nop.i 0 !! nop.i 0 !!!!
	(p20) ld1.a.nt1 r37 = [tp], r68 !! nop.i 0 !! nop.i 0 !!!!
	(p14) ld1.acq r61 = [r105] !! nop.i 0 !! nop.i 0 !!!!
	(p9) ld1.acq.d4 r109 = [r55] !! nop.i 0 !! nop.i 0 !!!!
	(p20) ld1.acq.nt1 r67 = [r44], -249 !! nop.i 0 !! nop.i 0 !!!!
	(p16) ld1.bias ret3 = [ret3], ret1 !! nop.i 0 !! nop.i 0 !!!!
	(p62) ld1.bias.d5 r56 = [r114] !! nop.i 0 !! nop.i 0 !!!!
	(p58) ld1.bias.nt2 r52 = [r8] !! nop.i 0 !! nop.i 0 !!!!
	(p15) ld1.c.clr r8 = [ret3], -256 !! nop.i 0 !! nop.i 0 !!!!
	(p44) ld1.c.clr.acq.d3 r22 = [gp] !! nop.i 0 !! nop.i 0 !!!!
	(p63) ld1.c.clr.acq.nt1 r25 = [r96], r108 !! nop.i 0 !! nop.i 0 !!!!
	(p17) ld1.c.clr.d1 r73 = [r5] !! nop.i 0 !! nop.i 0 !!!!
	(p50) ld1.c.clr.d7 r100 = [r43] !! nop.i 0 !! nop.i 0 !!!!
	(p19) ld1.c.clr.nta r102 = [r84], r33 !! nop.i 0 !! nop.i 0 !!!!
	(p62) ld1.c.nc.d2 r108 = [sp] !! nop.i 0 !! nop.i 0 !!!!
	(p54) ld1.c.nc.nt1 ret1 = [r64] !! nop.i 0 !! nop.i 0 !!!!
	(p43) ld1.c.nc.nta tp = [r73], -137 !! nop.i 0 !! nop.i 0 !!!!
	(p26) ld1.d6 r61 = [sp] !! nop.i 0 !! nop.i 0 !!!!
	(p43) ld1.nta r107 = [sp] !! nop.i 0 !! nop.i 0 !!!!
	(p40) ld1.s.d1 gp = [r99] !! nop.i 0 !! nop.i 0 !!!!
	(p13) ld1.s.d7 r94 = [tp] !! nop.i 0 !! nop.i 0 !!!!
	(p21) ld1.s.nta r90 = [r27], ret2 !! nop.i 0 !! nop.i 0 !!!!
	(p14) ld1.sa.d2 r99 = [r28] !! nop.i 0 !! nop.i 0 !!!!
	(p45) ld1.sa.nt1 r0 = [tp] !! nop.i 0 !! nop.i 0 !!!!
	(p57) ld1.sa.nta sp = [r62], -256 !! nop.i 0 !! nop.i 0 !!!!
	(p38) ld16.acq.d1 r43, ar25 = [ret2] !! nop.i 0 !! nop.i 0 !!!!
	(p32) ld16.acq.d4 gp = [r82] !! nop.i 0 !! nop.i 0 !!!!
	(p32) ld16.acq.d7 r72 = [r109] !! nop.i 0 !! nop.i 0 !!!!
	(p43) ld16.acq.nta r25 = [tp] !! nop.i 0 !! nop.i 0 !!!!
	(p25) ld16.d3 r121, ar.csd = [r61] !! nop.i 0 !! nop.i 0 !!!!
	(p32) ld16.d6 r34 = [r111] !! nop.i 0 !! nop.i 0 !!!!
	(p53) ld16.nt2 r76, ar.csd = [r63] !! nop.i 0 !! nop.i 0 !!!!
	(p50) ld2.a r104 = [r5] !! nop.i 0 !! nop.i 0 !!!!
	(p2) ld2.a.d4 r42 = [ret1] !! nop.i 0 !! nop.i 0 !!!!
	(p13) ld2.a.nt1 r37 = [r102], 124 !! nop.i 0 !! nop.i 0 !!!!
	(p50) ld2.acq r108 = [r28], r84 !! nop.i 0 !! nop.i 0 !!!!
	(p3) ld2.acq.d5 gp = [r38] !! nop.i 0 !! nop.i 0 !!!!
	(p61) ld2.acq.nt2 r26 = [r10] !! nop.i 0 !! nop.i 0 !!!!
	(p24) ld2.bias r93 = [r118], 65 !! nop.i 0 !! nop.i 0 !!!!
	(p20) ld2.bias.d6 r94 = [r107] !! nop.i 0 !! nop.i 0 !!!!
	(p8) ld2.bias.nta gp = [r118] !! nop.i 0 !! nop.i 0 !!!!
	(p57) ld2.c.clr.acq sp = [r126] !! nop.i 0 !! nop.i 0 !!!!
	(p24) ld2.c.clr.acq.d4 r125 = [r42] !! nop.i 0 !! nop.i 0 !!!!
	(p41) ld2.c.clr.acq.nt1 r51 = [r69], -256 !! nop.i 0 !! nop.i 0 !!!!
	(p24) ld2.c.clr.d2 r93 = [ret2] !! nop.i 0 !! nop.i 0 !!!!
	(p57) ld2.c.clr.nt1 r53 = [r74] !! nop.i 0 !! nop.i 0 !!!!
	(p8) ld2.c.clr.nta r45 = [r108], 1 !! nop.i 0 !! nop.i 0 !!!!
	(p19) ld2.c.nc.d3 r46 = [r80] !! nop.i 0 !! nop.i 0 !!!!
	(p8) ld2.c.nc.nt1 r45 = [r82], r64 !! nop.i 0 !! nop.i 0 !!!!
	(p19) ld2.d1 r100 = [r110] !! nop.i 0 !! nop.i 0 !!!!
	(p2) ld2.d7 r106 = [r100] !! nop.i 0 !! nop.i 0 !!!!
	(p42) ld2.nta r74 = [r29], r47 !! nop.i 0 !! nop.i 0 !!!!
	(p3) ld2.s.d2 r101 = [r49] !! nop.i 0 !! nop.i 0 !!!!
	(p14) ld2.s.nt1 r94 = [gp] !! nop.i 0 !! nop.i 0 !!!!
	(p1) ld2.s.nta r23 = [r18], 64 !! nop.i 0 !! nop.i 0 !!!!
	(p42) ld2.sa.d3 r17 = [r123] !! nop.i 0 !! nop.i 0 !!!!
	(p23) ld2.sa.nt1 r65 = [r101], r115 !! nop.i 0 !! nop.i 0 !!!!
	(p48) ld4 r87 = [r110] !! nop.i 0 !! nop.i 0 !!!!
	(p19) ld4.a.d1 r79 = [r95] !! nop.i 0 !! nop.i 0 !!!!
	(p18) ld4.a.d7 r10 = [r68] !! nop.i 0 !! nop.i 0 !!!!
	(p2) ld4.a.nta tp = [r105], r95 !! nop.i 0 !! nop.i 0 !!!!
	(p46) ld4.acq.d2 r68 = [r27] !! nop.i 0 !! nop.i 0 !!!!
	(p18) ld4.acq.nt1 r11 = [r0] !! nop.i 0 !! nop.i 0 !!!!
	(p36) ld4.acq.nta r114 = [r98], 255 !! nop.i 0 !! nop.i 0 !!!!
	(p41) ld4.bias.d3 r104 = [ret3] !! nop.i 0 !! nop.i 0 !!!!
	(p47) ld4.bias.nt1 r58 = [gp], tp !! nop.i 0 !! nop.i 0 !!!!
	(p38) ld4.c.clr r50 = [r66] !! nop.i 0 !! nop.i 0 !!!!
	(p11) ld4.c.clr.acq.d1 r6 = [r106] !! nop.i 0 !! nop.i 0 !!!!
	(p57) ld4.c.clr.acq.d7 r31 = [ret2] !! nop.i 0 !! nop.i 0 !!!!
	(p10) ld4.c.clr.acq.nta r84 = [r117], r18 !! nop.i 0 !! nop.i 0 !!!!
	(p15) ld4.c.clr.d5 r76 = [r92] !! nop.i 0 !! nop.i 0 !!!!
	(p22) ld4.c.clr.nt2 r97 = [r98] !! nop.i 0 !! nop.i 0 !!!!
	(p20) ld4.c.nc r77 = [r113], -9 !! nop.i 0 !! nop.i 0 !!!!
	(p15) ld4.c.nc.d6 r19 = [r87] !! nop.i 0 !! nop.i 0 !!!!
	(p26) ld4.c.nc.nta r80 = [r73] !! nop.i 0 !! nop.i 0 !!!!
	(p17) ld4.d4 ret3 = [r125] !! nop.i 0 !! nop.i 0 !!!!
	(p32) ld4.nt1 r115 = [r90], -113 !! nop.i 0 !! nop.i 0 !!!!
	(p11) ld4.s r21 = [r59], r58 !! nop.i 0 !! nop.i 0 !!!!
	(p37) ld4.s.d5 r88 = [r25] !! nop.i 0 !! nop.i 0 !!!!
	(p59) ld4.s.nt2 r27 = [r14] !! nop.i 0 !! nop.i 0 !!!!
	(p52) ld4.sa r3 = [r6], -199 !! nop.i 0 !! nop.i 0 !!!!
	(p7) ld4.sa.d6 r87 = [r79] !! nop.i 0 !! nop.i 0 !!!!
	(p41) ld4.sa.nta r16 = [r19] !! nop.i 0 !! nop.i 0 !!!!
	(p55) ld8.a r109 = [ret3] !! nop.i 0 !! nop.i 0 !!!!
	(p52) ld8.a.d4 r123 = [r109] !! nop.i 0 !! nop.i 0 !!!!
	(p32) ld8.a.nt1 r106 = [r4], -256 !! nop.i 0 !! nop.i 0 !!!!
	(p18) ld8.acq r69 = [r76], r45 !! nop.i 0 !! nop.i 0 !!!!
	(p44) ld8.acq.d5 r25 = [gp] !! nop.i 0 !! nop.i 0 !!!!
	(p25) ld8.acq.nt2 r47 = [r16] !! nop.i 0 !! nop.i 0 !!!!
	(p26) ld8.bias r86 = [r37], -52 !! nop.i 0 !! nop.i 0 !!!!
	(p33) ld8.bias.d6 r47 = [r51] !! nop.i 0 !! nop.i 0 !!!!
	(p47) ld8.bias.nta r32 = [r9] !! nop.i 0 !! nop.i 0 !!!!
	(p14) ld8.c.clr.acq sp = [r73] !! nop.i 0 !! nop.i 0 !!!!
	(p49) ld8.c.clr.acq.d4 r15 = [r97] !! nop.i 0 !! nop.i 0 !!!!
	(p28) ld8.c.clr.acq.nt1 r10 = [r33], 255 !! nop.i 0 !! nop.i 0 !!!!
	(p42) ld8.c.clr.d2 r58 = [r118] !! nop.i 0 !! nop.i 0 !!!!
	(p9) ld8.c.clr.nt1 r112 = [r73] !! nop.i 0 !! nop.i 0 !!!!
	(p4) ld8.c.clr.nta r25 = [r84], -99 !! nop.i 0 !! nop.i 0 !!!!
	(p47) ld8.c.nc.d3 r73 = [r37] !! nop.i 0 !! nop.i 0 !!!!
	(p28) ld8.c.nc.nt1 r104 = [r91], r86 !! nop.i 0 !! nop.i 0 !!!!
	(p55) ld8.d1 r33 = [r35] !! nop.i 0 !! nop.i 0 !!!!
	(p35) ld8.d7 r75 = [r27] !! nop.i 0 !! nop.i 0 !!!!
	(p48) ld8.fill.d3 r5 = [r28] !! nop.i 0 !! nop.i 0 !!!!
	(p11) ld8.fill.nt1 ret1 = [r98], r86 !! nop.i 0 !! nop.i 0 !!!!
	(p45) ld8.mov r71 = [r60], T !! nop.i 0 !! nop.i 0 !!!!
	(p4) ld8.nta r127 = [ret3], r105 !! nop.i 0 !! nop.i 0 !!!!
	(p45) ld8.s.d2 r51 = [r59] !! nop.i 0 !! nop.i 0 !!!!
	(p39) ld8.s.nt1 r18 = [r92] !! nop.i 0 !! nop.i 0 !!!!
	(p8) ld8.s.nta r33 = [r74], -138 !! nop.i 0 !! nop.i 0 !!!!
	(p13) ld8.sa.d3 r23 = [r74] !! nop.i 0 !! nop.i 0 !!!!
	(p23) ld8.sa.nt1 ret1 = [r65], r5 !! nop.i 0 !! nop.i 0 !!!!
	(p14) ldf.fill f21 = [r9] !! nop.i 0 !! nop.i 0 !!!!
	(p30) ldf.fill.d4 farg1 = [r17] !! nop.i 0 !! nop.i 0 !!!!
	(p58) ldf.fill.nt1 f15 = [r45], 250 !! nop.i 0 !! nop.i 0 !!!!
	(p63) ldf8 f125 = [r84], r124 !! nop.i 0 !! nop.i 0 !!!!
	(p17) ldf8.a.d2 f111 = [r116] !! nop.i 0 !! nop.i 0 !!!!
	(p39) ldf8.a.nt1 fret1 = [ret2] !! nop.i 0 !! nop.i 0 !!!!
	(p44) ldf8.a.nta f107 = [r46], -101 !! nop.i 0 !! nop.i 0 !!!!
	(p37) ldf8.c.clr.d3 f89 = [r16] !! nop.i 0 !! nop.i 0 !!!!
	(p19) ldf8.c.clr.nt1 f21 = [r20], r78 !! nop.i 0 !! nop.i 0 !!!!
	(p61) ldf8.c.nc f83 = [r42] !! nop.i 0 !! nop.i 0 !!!!
	(p9) ldf8.c.nc.d4 farg4 = [r63] !! nop.i 0 !! nop.i 0 !!!!
	(p56) ldf8.c.nc.nt1 f95 = [r29], -157 !! nop.i 0 !! nop.i 0 !!!!
	(p38) ldf8.d2 f15 = [gp] !! nop.i 0 !! nop.i 0 !!!!
	(p33) ldf8.nt1 f94 = [r123] !! nop.i 0 !! nop.i 0 !!!!
	(p19) ldf8.nta f33 = [r59], -93 !! nop.i 0 !! nop.i 0 !!!!
	(p31) ldf8.s.d3 f45 = [r37] !! nop.i 0 !! nop.i 0 !!!!
	(p22) ldf8.s.nt1 f51 = [r105], r50 !! nop.i 0 !! nop.i 0 !!!!
	(p28) ldf8.sa f73 = [r36] !! nop.i 0 !! nop.i 0 !!!!
	(p45) ldf8.sa.d4 f86 = [r50] !! nop.i 0 !! nop.i 0 !!!!
	(p22) ldf8.sa.nt1 f59 = [r95], 223 !! nop.i 0 !! nop.i 0 !!!!
	(p22) ldfd f125 = [gp], r50 !! nop.i 0 !! nop.i 0 !!!!
	(p42) ldfd.a.d2 f103 = [r98] !! nop.i 0 !! nop.i 0 !!!!
	(p1) ldfd.a.nt1 fret0 = [r108] !! nop.i 0 !! nop.i 0 !!!!
	(p38) ldfd.a.nta f104 = [gp], 178 !! nop.i 0 !! nop.i 0 !!!!
	(p38) ldfd.c.clr.d3 f19 = [r123] !! nop.i 0 !! nop.i 0 !!!!
	(p18) ldfd.c.clr.nt1 f38 = [r37], r16 !! nop.i 0 !! nop.i 0 !!!!
	(p47) ldfd.c.nc f50 = [r109] !! nop.i 0 !! nop.i 0 !!!!
	(p17) ldfd.c.nc.d4 f81 = [ret1] !! nop.i 0 !! nop.i 0 !!!!
	(p53) ldfd.c.nc.nt1 farg2 = [r85], 255 !! nop.i 0 !! nop.i 0 !!!!
	(p7) ldfd.d2 f61 = [r22] !! nop.i 0 !! nop.i 0 !!!!
	(p57) ldfd.nt1 f125 = [r67] !! nop.i 0 !! nop.i 0 !!!!
	(p49) ldfd.nta f64 = [r84], 158 !! nop.i 0 !! nop.i 0 !!!!
	(p43) ldfd.s.d3 farg2 = [ret2] !! nop.i 0 !! nop.i 0 !!!!
	(p52) ldfd.s.nt1 f99 = [r90], r80 !! nop.i 0 !! nop.i 0 !!!!
	(p53) ldfd.sa f22 = [r61] !! nop.i 0 !! nop.i 0 !!!!
	(p25) ldfd.sa.d4 f42 = [r58] !! nop.i 0 !! nop.i 0 !!!!
	(p36) ldfd.sa.nt1 f20 = [r41], -208 !! nop.i 0 !! nop.i 0 !!!!
	(p42) ldfe f28 = [r69], r108 !! nop.i 0 !! nop.i 0 !!!!
	(p29) ldfe.a.d2 f54 = [r23] !! nop.i 0 !! nop.i 0 !!!!
	(p17) ldfe.a.nt1 f61 = [r32] !! nop.i 0 !! nop.i 0 !!!!
	(p58) ldfe.a.nta f52 = [r62], 222 !! nop.i 0 !! nop.i 0 !!!!
	(p16) ldfe.c.clr.d3 f49 = [r39] !! nop.i 0 !! nop.i 0 !!!!
	(p54) ldfe.c.clr.nt1 f74 = [r48], ret2 !! nop.i 0 !! nop.i 0 !!!!
	(p47) ldfe.c.nc f25 = [r12] !! nop.i 0 !! nop.i 0 !!!!
	(p37) ldfe.c.nc.d4 fret2 = [r4] !! nop.i 0 !! nop.i 0 !!!!
	(p39) ldfe.c.nc.nt1 f90 = [r65], 101 !! nop.i 0 !! nop.i 0 !!!!
	(p39) ldfe.d2 fret7 = [r83] !! nop.i 0 !! nop.i 0 !!!!
	(p51) ldfe.nt1 f18 = [r95] !! nop.i 0 !! nop.i 0 !!!!
	(p37) ldfe.nta f54 = [r100], -22 !! nop.i 0 !! nop.i 0 !!!!
	(p20) ldfe.s.d3 fret3 = [r32] !! nop.i 0 !! nop.i 0 !!!!
	(p25) ldfe.s.nt1 farg7 = [r64], r17 !! nop.i 0 !! nop.i 0 !!!!
	(p62) ldfe.sa f61 = [r15] !! nop.i 0 !! nop.i 0 !!!!
	(p36) ldfe.sa.d4 f126 = [r108] !! nop.i 0 !! nop.i 0 !!!!
	(p51) ldfe.sa.nt1 f113 = [r78], 31 !! nop.i 0 !! nop.i 0 !!!!
	(p41) ldfp8 f114, farg6 = [r42], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p58) ldfp8.a.nta f69, f114 = [r107], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p27) ldfp8.c.clr.nta f75, f92 = [r47], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p48) ldfp8.c.nc.nta f26, f19 = [r97], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p1) ldfp8.s f75, f25 = [sp], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p31) ldfp8.sa f62, f14 = [r64], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p24) ldfpd farg2, f123 = [r103], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p34) ldfpd.a.nta f36, f67 = [r73], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p41) ldfpd.c.clr.nta f123, f8 = [gp], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p54) ldfpd.c.nc.nta f20, fret5 = [r80], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p3) ldfpd.s f56, f91 = [r20], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p5) ldfpd.sa f41, f94 = [r49], 16 !! nop.i 0 !! nop.i 0 !!!!
	(p13) ldfps fret6, farg3 = [r49], 8 !! nop.i 0 !! nop.i 0 !!!!
	(p63) ldfps.a.nta farg5, f79 = [r121], 8 !! nop.i 0 !! nop.i 0 !!!!
	(p7) ldfps.c.clr.nta f11, f91 = [r44], 8 !! nop.i 0 !! nop.i 0 !!!!
	(p3) ldfps.c.nc.nta fret7, f103 = [sp], 8 !! nop.i 0 !! nop.i 0 !!!!
	(p18) ldfps.s f35, f16 = [r46], 8 !! nop.i 0 !! nop.i 0 !!!!
	(p50) ldfps.sa f39, farg1 = [r1], 8 !! nop.i 0 !! nop.i 0 !!!!
	(p22) ldfs f44 = [r44], ret2 !! nop.i 0 !! nop.i 0 !!!!
	(p16) ldfs.a.d2 fret5 = [r107] !! nop.i 0 !! nop.i 0 !!!!
	(p13) ldfs.a.nt1 f89 = [r16] !! nop.i 0 !! nop.i 0 !!!!
	(p43) ldfs.a.nta f83 = [r58], 255 !! nop.i 0 !! nop.i 0 !!!!
	(p36) ldfs.c.clr.d3 farg6 = [ret2] !! nop.i 0 !! nop.i 0 !!!!
	(p16) ldfs.c.clr.nt1 f28 = [r100], r112 !! nop.i 0 !! nop.i 0 !!!!
	(p14) ldfs.c.nc fret6 = [r101] !! nop.i 0 !! nop.i 0 !!!!
	(p44) ldfs.c.nc.d4 f27 = [r66] !! nop.i 0 !! nop.i 0 !!!!
	(p9) ldfs.c.nc.nt1 farg1 = [tp], -51 !! nop.i 0 !! nop.i 0 !!!!
	(p5) ldfs.d2 f52 = [r79] !! nop.i 0 !! nop.i 0 !!!!
	(p5) ldfs.nt1 farg7 = [r105] !! nop.i 0 !! nop.i 0 !!!!
	(p2) ldfs.nta f99 = [r104], -181 !! nop.i 0 !! nop.i 0 !!!!
	(p0) ldfs.s.d3 f49 = [r109] !! nop.i 0 !! nop.i 0 !!!!
	(p30) ldfs.s.nt1 f63 = [r117], r82 !! nop.i 0 !! nop.i 0 !!!!
	(p16) ldfs.sa f55 = [r71] !! nop.i 0 !! nop.i 0 !!!!
	(p51) ldfs.sa.d4 fret6 = [r120] !! nop.i 0 !! nop.i 0 !!!!
	(p35) ldfs.sa.nt1 fret4 = [ret0], 203 !! nop.i 0 !! nop.i 0 !!!!
	(p31) lfetch [r19], r85 !! nop.i 0 !! nop.i 0 !!!!
	(p26) lfetch.count.d3 [r126], 55, 128 !! nop.i 0 !! nop.i 0 !!!!
	(p39) lfetch.count.nt2 [r100], 64, 832 !! nop.i 0 !! nop.i 0 !!!!
	(p15) lfetch.d1 [ret2], r74 !! nop.i 0 !! nop.i 0 !!!!
	(p52) lfetch.d3 [r105], r35 !! nop.i 0 !! nop.i 0 !!!!
	(p51) lfetch.d5 [r119], r22 !! nop.i 0 !! nop.i 0 !!!!
	(p33) lfetch.d7 [r96], r27 !! nop.i 0 !! nop.i 0 !!!!
	(p14) lfetch.excl.d0 [r28], r46 !! nop.i 0 !! nop.i 0 !!!!
	(p37) lfetch.excl.d2 [r122], r4 !! nop.i 0 !! nop.i 0 !!!!
	(p45) lfetch.excl.d4 [r33], sp !! nop.i 0 !! nop.i 0 !!!!
	(p1) lfetch.excl.d6 [r65], r119 !! nop.i 0 !! nop.i 0 !!!!
	(p38) lfetch.excl.nt1 [r21], r101 !! nop.i 0 !! nop.i 0 !!!!
	(p3) lfetch.excl.nta [r45], r79 !! nop.i 0 !! nop.i 0 !!!!
	(p39) lfetch.fault.d0 [r13], r68 !! nop.i 0 !! nop.i 0 !!!!
	(p31) lfetch.fault.d2 [r33], tp !! nop.i 0 !! nop.i 0 !!!!
	(p7) lfetch.fault.d4 [r111], tp !! nop.i 0 !! nop.i 0 !!!!
	(p7) lfetch.fault.d6 [r32], r125 !! nop.i 0 !! nop.i 0 !!!!
	(p23) lfetch.fault.excl [r56], r37 !! nop.i 0 !! nop.i 0 !!!!
	(p50) lfetch.fault.excl.d1 [r44], r15 !! nop.i 0 !! nop.i 0 !!!!
	(p7) lfetch.fault.excl.d3 [r79], r27 !! nop.i 0 !! nop.i 0 !!!!
	(p26) lfetch.fault.excl.d5 [r123], r63 !! nop.i 0 !! nop.i 0 !!!!
	(p37) lfetch.fault.excl.d7 [ret2], r17 !! nop.i 0 !! nop.i 0 !!!!
	(p7) lfetch.fault.excl.nt2 [gp], r107 !! nop.i 0 !! nop.i 0 !!!!
	(p25) lfetch.fault.nt1 [r58], r14 !! nop.i 0 !! nop.i 0 !!!!
	(p27) lfetch.fault.nta [ret2], r47 !! nop.i 0 !! nop.i 0 !!!!
	(p54) lfetch.nt2 [r109], r15 !! nop.i 0 !! nop.i 0 !!!!
	mf.a !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! mix4.r r81 = r73, r27 !! nop.i 0 !!!!
	nop.m 0 !! mov r123 = 1336167 !! nop.i 0 !!!!
	nop.m 0 !! mov r89 = 686989 !! nop.i 0 !!!!
	nop.m 0 !! mov pr = r68, -65536 !! nop.i 0 !!!!
	mov cr.iip = r39 !! nop.i 0 !! nop.i 0 !!!!
	mov rr[r32] = r82 !! nop.i 0 !! nop.i 0 !!!!
	mov msr[r9] = r113 !! nop.i 0 !! nop.i 0 !!!!
	mov gp = pmd[r25] !! nop.i 0 !! nop.i 0 !!!!
	mov ar.fsr = ret2 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! mov.imp rp = r110, T+9984 !! nop.i 0 !!!!
	nop.m 0 !! mov.ret.dptk.imp b7 = r110, T+8736 !! nop.i 0 !!!!
	nop.m 0 !! movl r44 = 10199408133673319081 !!!!
	nop.m 0 !! movl r77 = 9878101162780181554 !!!!
	nop.m 0 !! mux1 ret2 = r86, @alt !! nop.i 0 !!!!
	nop.m 0 !! nop 0 !! nop.i 0 !!!!
	nop.m 0 !! or r116 = r32, r49 !! nop.i 0 !!!!
	nop.m 0 !! padd1.sss gp = ret0, r123 !! nop.i 0 !!!!
	nop.m 0 !! padd2.uuu r45 = r125, r95 !! nop.i 0 !!!!
	nop.m 0 !! pavgsub1 r97 = r69, r85 !! nop.i 0 !!!!
	nop.m 0 !! pcmp4.eq gp = r10, r25 !! nop.i 0 !!!!
	nop.m 0 !! pmpy2.l r62 = r18, r43 !! nop.i 0 !!!!
	probe.r tp = r103, 3 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! psad1 r12 = r4, r124 !! nop.i 0 !!!!
	nop.m 0 !! pshr2 r82 = r34, r65 !! nop.i 0 !!!!
	nop.m 0 !! pshr4.u r117 = r87, r92 !! nop.i 0 !!!!
	nop.m 0 !! psub1.uuu r48 = r87, r104 !! nop.i 0 !!!!
	ptc.e ret3 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! nop.i 0 !! rfi !!!!
	(p4) setf.sig farg4 = gp !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! (p3) shr r19 = gp, r79 !! nop.i 0 !!!!
	(p19) ssm 16777215 !! nop.i 0 !! nop.i 0 !!!!
	(p25) st1.d4 [r15] = r85 !! nop.i 0 !! nop.i 0 !!!!
	(p5) st1.nta [tp] = r31 !! nop.i 0 !! nop.i 0 !!!!
	(p59) st1.rel.d3 [ret0] = r7 !! nop.i 0 !! nop.i 0 !!!!
	(p38) st1.rel.nt2 [r32] = r63 !! nop.i 0 !! nop.i 0 !!!!
	(p17) st16.d1 [r1] = r79 !! nop.i 0 !! nop.i 0 !!!!
	(p14) st16.d4 [r88] = r72 !! nop.i 0 !! nop.i 0 !!!!
	(p47) st16.d7 [r96] = r113 !! nop.i 0 !! nop.i 0 !!!!
	(p19) st16.nta [r15] = ret0 !! nop.i 0 !! nop.i 0 !!!!
	(p62) st16.rel.d2 [r26] = r19 !! nop.i 0 !! nop.i 0 !!!!
	(p21) st16.rel.d5 [r57] = r77 !! nop.i 0 !! nop.i 0 !!!!
	(p5) st16.rel.nt1 [r96] = r70, ar25 !! nop.i 0 !! nop.i 0 !!!!
	(p60) st2 [r108] = r72, 112 !! nop.i 0 !! nop.i 0 !!!!
	(p19) st2.d6 [r16] = r41 !! nop.i 0 !! nop.i 0 !!!!
	(p55) st2.rel [r115] = tp !! nop.i 0 !! nop.i 0 !!!!
	(p15) st2.rel.d5 [r124] = r98 !! nop.i 0 !! nop.i 0 !!!!
	(p1) st2.rel.nta [r97] = r56, 171 !! nop.i 0 !! nop.i 0 !!!!
	(p60) st4.d4 [r78] = r23 !! nop.i 0 !! nop.i 0 !!!!
	(p24) st4.nta [r118] = r21 !! nop.i 0 !! nop.i 0 !!!!
	(p29) st4.rel.d3 [r60] = r35 !! nop.i 0 !! nop.i 0 !!!!
	(p27) st4.rel.nt2 [ret2] = r85 !! nop.i 0 !! nop.i 0 !!!!
	(p46) st8.d2 [r70] = r116 !! nop.i 0 !! nop.i 0 !!!!
	(p56) st8.nt1 [gp] = r114 !! nop.i 0 !! nop.i 0 !!!!
	(p46) st8.rel.d1 [r96] = r10 !! nop.i 0 !! nop.i 0 !!!!
	(p5) st8.rel.d7 [r121] = r20 !! nop.i 0 !! nop.i 0 !!!!
	(p13) st8.spill [r57] = r87, -240 !! nop.i 0 !! nop.i 0 !!!!
	(p46) st8.spill.d6 [r15] = r30 !! nop.i 0 !! nop.i 0 !!!!
	(p52) stf.spill [r79] = f108 !! nop.i 0 !! nop.i 0 !!!!
	(p56) stf.spill.d5 [ret0] = f125 !! nop.i 0 !! nop.i 0 !!!!
	(p18) stf.spill.nta [r36] = farg2, 216 !! nop.i 0 !! nop.i 0 !!!!
	(p13) stf8.d4 [r62] = f37 !! nop.i 0 !! nop.i 0 !!!!
	(p48) stf8.nta [r125] = f126 !! nop.i 0 !! nop.i 0 !!!!
	(p59) stfd.d3 [sp] = f20 !! nop.i 0 !! nop.i 0 !!!!
	(p28) stfd.nt2 [ret1] = fret3 !! nop.i 0 !! nop.i 0 !!!!
	(p50) stfe.d2 [r45] = f14 !! nop.i 0 !! nop.i 0 !!!!
	(p20) stfe.nt1 [r103] = f60 !! nop.i 0 !! nop.i 0 !!!!
	(p35) stfs.d1 [r85] = f119 !! nop.i 0 !! nop.i 0 !!!!
	(p0) stfs.d7 [ret1] = f79 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! (p25) sub r20 = r16, r4, 1 !! nop.i 0 !!!!
	(p17) sync.i !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! (p9) tbit.nz.and.orcm p23, p28 = r113, 0 !! nop.i 0 !!!!
	nop.m 0 !! (p60) tbit.nz.or.andcm p60, p27 = sp, 13 !! nop.i 0 !!!!
	nop.m 0 !! (p53) tbit.z p33, p54 = sp, 50 !! nop.i 0 !!!!
	nop.m 0 !! (p19) tbit.z.andcm p33, p32 = r105, 63 !! nop.i 0 !!!!
	nop.m 0 !! (p16) tbit.z.orcm p41, p30 = r1, 14 !! nop.i 0 !!!!
	nop.m 0 !! (p61) tf.nz p62, p14 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p1) tf.nz.and p60, p41 = 63 !! nop.i 0 !!!!
	nop.m 0 !! (p21) tf.nz.and p10 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p18) tf.nz.and.orcm p8 = 53 !! nop.i 0 !!!!
	nop.m 0 !! (p23) tf.nz.andcm p26, p48 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p52) tf.nz.or p0, p45 = 35 !! nop.i 0 !!!!
	nop.m 0 !! (p16) tf.nz.or p36 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p10) tf.nz.or.andcm p59 = 43 !! nop.i 0 !!!!
	nop.m 0 !! (p45) tf.nz.orcm p50, p3 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p31) tf.nz.unc p2, p33 = 32 !! nop.i 0 !!!!
	nop.m 0 !! (p25) tf.nz.unc p1 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p22) tf.z p9 = 32 !! nop.i 0 !!!!
	nop.m 0 !! (p36) tf.z.and p3, p48 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p23) tf.z.and.orcm p61, p27 = 56 !! nop.i 0 !!!!
	nop.m 0 !! (p49) tf.z.and.orcm p14 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p40) tf.z.andcm p60 = 38 !! nop.i 0 !!!!
	nop.m 0 !! (p24) tf.z.or p3, p50 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p61) tf.z.or.andcm p5, p57 = 58 !! nop.i 0 !!!!
	nop.m 0 !! (p8) tf.z.or.andcm p38 = @mpy !! nop.i 0 !!!!
	nop.m 0 !! (p63) tf.z.orcm p18 = 52 !! nop.i 0 !!!!
	nop.m 0 !! (p37) tf.z.unc p6, p20 = @mpy !! nop.i 0 !!!!
	(p21) thash r31 = r85 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! (p33) tnat.nz.and.orcm p47 = r81 !! nop.i 0 !!!!
	nop.m 0 !! (p9) tnat.nz.or.andcm p39 = r5 !! nop.i 0 !!!!
	nop.m 0 !! (p51) tnat.z p33 = r89 !! nop.i 0 !!!!
	nop.m 0 !! (p51) tnat.z.andcm p5 = r26 !! nop.i 0 !!!!
	nop.m 0 !! (p23) tnat.z.orcm p34 = r68 !! nop.i 0 !!!!
	nop.m 0 !! (p41) unpack1.l r47 = r87, r71 !! nop.i 0 !!!!
	(p55) xchg1 r44 = [r71], r53 !! nop.i 0 !! nop.i 0 !!!!
	(p36) xchg4 r98 = [r105], r11 !! nop.i 0 !! nop.i 0 !!!!
	nop.m 0 !! (p0) xma.h f100 = f33, f36, f112 !! nop.i 0 !!!!
	nop.m 0 !! (p20) xmpy.l f111 = f70, fret1 !! nop.i 0 !!!!
	nop.m 0 !! (p5) zxt4 sp = tp !! nop.i 0 !!!!
	.extern ext
start:	alloc r34 = ar.pfs, 2, 3, 4, 0 !! add loc0 = in0, in1 !! add out3 = loc2, out0 !!!!
	ld8 r1 = [r2] !!!! ld8 r3 = [r1] !! add r5 = r6, r7 !!!!
	ld8 r1 = [r2] !! add r3 = r4, r5 !!!! add r6 = r3, r7 !!!!
	ld8 r1 = [r2] !!!! !!
	ld8 r3 = [r1] !!
	add r5 = r6, r7
	add r1 = r2, r3 !! add r4 = r5, r6 !! add r7 = r8, r9
	ld8 r1 = [r2] !!!!
	ld8 r1 = [r2] !! add r3 = r4, r5
	ld8 r1 = [r2] !! ld8 r3 = [r4] !!!!
	ld8 r1 = [r2] !! fma f6 = f2, f3, f4
	nop.m 0 !! alloc r35 = ar.pfs, 0, 4, 0, 0 !! nop.i 0 !!!!
	itc.d r9 !! nop.m 0 !! nop.i 0 !!!!
	nop.m 0 !! nop.i 0 !! cover
	nop 1 !! nop 2 !! nop.i 3 !!!!
	break 1 !! nop.i 2 !! break 3
	hint @pause !! hint @priority !! nop.i 0
	chk.s r1, start !! chk.s r2, start !! nop.i 0 !!!!
	mov r1 = ar.unat !! mov r2 = ar.lc !! mov r3 = ar48
	(p7) mov ar.ccv = r5 !! (p6) mov ar.ec = r4 !! nop.i 0 !!!!
	nop.m 0 !! movl r8 = 0xfedcba9876543210 !!!!
	nop.m 0 !! brl.call.sptk.many b0 = start !!!!
	nop.m 0 !! nop.i 0 !! brp.sptk start, there !!!!
there:	nop.m 0 !! nop.i 0 !! br.cond.sptk.few start
	nop.m 0 !! fclass.m p1, p2 = f3, @nat !! mux1 r1 = r2, @rev
	nop.m 0 !! fclass.m p3, p4 = f5, #nat|#qnan !! nop.i 0
	nop.m 0 !! mov b1 = r3, there !! br.ret.sptk.many rp !!!!
