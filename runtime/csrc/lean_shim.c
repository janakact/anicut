#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef LEAN_REGISTRY_INIT
#define LEAN_REGISTRY_INIT initialize_anicut_Examples_Registry
#endif

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
extern lean_object *LEAN_REGISTRY_INIT(uint8_t builtin);

/* Universal single-source ABI exported by any Lean pipeline registry */
extern lean_object *lean_pipeline_list_json(uint8_t dummy);
extern lean_object *lean_pipeline_manifest_json(lean_object *pid);
extern lean_object *lean_pipeline_new(lean_object *pid);
extern lean_object *lean_pipeline_step_json(lean_object *lp, lean_object *input_json);
extern lean_object *lean_pipeline_deliver(lean_object *lp, uint64_t idx);
extern lean_object *lean_pipeline_drain(lean_object *lp);
extern uint64_t lean_pipeline_inflight(lean_object *lp);
extern uint64_t lean_pipeline_weight(lean_object *lp, uint64_t target_id);

static int g_runtime_initialized = 0;

int pipeline_runtime_init(void) {
    if (g_runtime_initialized) {
        return 0;
    }
    lean_initialize_runtime_module();
    lean_object *res = LEAN_REGISTRY_INIT(1);
    if (lean_io_result_is_ok(res)) {
        lean_dec_ref(res);
    } else {
        lean_io_result_show_error(res);
        lean_dec(res);
        return -1;
    }
    lean_io_mark_end_initialization();
    g_runtime_initialized = 1;
    return 0;
}

void pipeline_thread_init(void) {
    lean_initialize_thread();
}

void pipeline_thread_finalize(void) {
    lean_finalize_thread();
}

static char *copy_lean_string(lean_object *str_obj) {
    const char *cstr = lean_string_cstr(str_obj);
    size_t len = strlen(cstr);
    char *copy = (char *)malloc(len + 1);
    if (copy != NULL) {
        memcpy(copy, cstr, len + 1);
    }
    return copy;
}

void pipeline_free_string(char *s) {
    if (s != NULL) {
        free(s);
    }
}

char *pipeline_list_json(void) {
    lean_object *s = lean_pipeline_list_json(0);
    char *copy = copy_lean_string(s);
    lean_dec(s);
    return copy;
}

char *pipeline_manifest_json(const char *pipeline_id) {
    lean_object *pid = lean_mk_string(pipeline_id != NULL ? pipeline_id : "");
    lean_object *s = lean_pipeline_manifest_json(pid);
    char *copy = copy_lean_string(s);
    lean_dec(s);
    return copy;
}

void *pipeline_new(const char *pipeline_id) {
    lean_object *pid = lean_mk_string(pipeline_id != NULL ? pipeline_id : "");
    return (void *)lean_pipeline_new(pid);
}

void pipeline_free(void *handle) {
    if (handle != NULL) {
        lean_dec((lean_object *)handle);
    }
}

char *pipeline_step_json(void **handle_ptr, const char *input_json) {
    if (handle_ptr == NULL || *handle_ptr == NULL) {
        return NULL;
    }
    lean_object *lp = (lean_object *)(*handle_ptr);
    lean_object *inp = lean_mk_string(input_json != NULL ? input_json : "{}");
    lean_object *pair = lean_pipeline_step_json(lp, inp);
    lean_object *new_lp = lean_ctor_get(pair, 0);
    lean_object *out_str = lean_ctor_get(pair, 1);
    lean_inc(new_lp);
    char *result = copy_lean_string(out_str);
    lean_dec(pair);
    *handle_ptr = (void *)new_lp;
    return result;
}

char *pipeline_deliver(void **handle_ptr, uint64_t idx) {
    if (handle_ptr == NULL || *handle_ptr == NULL) {
        return NULL;
    }
    lean_object *lp = (lean_object *)(*handle_ptr);
    lean_object *pair = lean_pipeline_deliver(lp, idx);
    lean_object *new_lp = lean_ctor_get(pair, 0);
    lean_object *out_str = lean_ctor_get(pair, 1);
    lean_inc(new_lp);
    char *result = copy_lean_string(out_str);
    lean_dec(pair);
    *handle_ptr = (void *)new_lp;
    return result;
}

char *pipeline_drain(void **handle_ptr) {
    if (handle_ptr == NULL || *handle_ptr == NULL) {
        return NULL;
    }
    lean_object *lp = (lean_object *)(*handle_ptr);
    lean_object *pair = lean_pipeline_drain(lp);
    lean_object *new_lp = lean_ctor_get(pair, 0);
    lean_object *out_str = lean_ctor_get(pair, 1);
    lean_inc(new_lp);
    char *result = copy_lean_string(out_str);
    lean_dec(pair);
    *handle_ptr = (void *)new_lp;
    return result;
}

uint64_t pipeline_inflight(void *handle) {
    if (handle == NULL) {
        return 0;
    }
    lean_object *lp = (lean_object *)handle;
    lean_inc(lp);
    return lean_pipeline_inflight(lp);
}

uint64_t pipeline_weight(void *handle, uint64_t target_id) {
    if (handle == NULL) {
        return 0;
    }
    lean_object *lp = (lean_object *)handle;
    lean_inc(lp);
    return lean_pipeline_weight(lp, target_id);
}
